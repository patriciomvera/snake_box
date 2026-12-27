import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s43430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040507) (lf 90170020102166) (lf 57349)) (node (lf 10551816850382935736334) (lf 1134993975838007326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 109961766567966) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 675621316220600340) (lf 761939) (lf 761939))) (node (node (lf 1122313) (lf 3473693) (lf 882796791798988838) (lf 1122313)) (node (lf 6715398561535624495238) (lf 954875276826345539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 100067101294636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 138001863278660) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204107) (lf 3391821) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142112669538808283150) (lf 86871082516496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249052440094493458444) (lf 8855392017465150701620) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 7527046286976412385308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 123159530176596) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175194287) (lf 81373390077966) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1597579) (lf 140204310388927) (lf 7969822184643240591382) (lf 1597579)) (node (lf 1286289) (lf 900814488306475052) (lf 1286289) (lf 1286289)) (node (lf 8523341879) (lf 139648580960286) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 16845553686) (lf 1826971) (lf 1826971))) (node (node (lf 900812293645844612) (lf 3227943) (lf 118760544075846) (lf 900812293645844612)) (node (lf 10920724715757726105608) (lf 1080981565829988419) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852103) (lf 9298239971626505338924) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892547) (lf 6124949611188743929864) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3490133) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 8855220860888101011472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 8265060179407863906358) (lf 16040845455) (lf 16040845455)) (node (lf 1080992019110461640) (lf 78074720927756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145171) (lf 756694357259911184) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 100066027552796) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834291348) (lf 139653010145376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175186152) (lf 9530114062) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 11677491246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12752224440) (lf 9371846801737359360040) (lf 12752224440) (lf 12752224440)) (node (lf 6241755165) (lf 1130504672680280102) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932939) (lf 3391797) (lf 8560172056890246201400) (lf 42333143932939)) (node (lf 1044936279962452104) (lf 16107044931) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135164195684672269221896) (lf 8855337970971087274030) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908965) (lf 7231799291609604079624) (lf 1908965) (lf 1908965))) (node (node (lf 1225023080250851336) (lf 3473761) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 8855355968876922372112) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192721) (lf 139650191573046) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980467885) (lf 7969669056758351577100) (lf 16980467885) (lf 16980467885))) (node (node (lf 5973155863) (lf 9664225296) (lf 5973155863) (lf 5973155863)) (node (lf 12416639145) (lf 9298113862040845713436) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 8560027921910960783380) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617368583) (lf 3326223) (lf 9076680879959936892964) (lf 2617368583)) (node (lf 30239724216359) (lf 1008913531129298998) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 9298239969427482083368) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338079) (lf 2056272) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720901) (lf 3178821) (lf 972886377069412422) (lf 86321394720901)) (node (lf 1351112876580225060) (lf 6198808649475800924176) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1044953874296258696) (lf 138550143057966) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 139647641436176) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 1135035764260307116) (lf 127552744914956) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 1269907) (lf 954848888547205148) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 7895981169550786134046) (lf 2056381) (lf 2056381)) (node (lf 5973401685) (lf 10403020812) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 8560117993903508357140) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 8560027923010472411158) (lf 77978150488493595035746308)) (node (lf 10671546511) (lf 1144021518340046878) (lf 10671546511) (lf 10671546511)) (node (lf 1548461) (lf 112160789856286) (lf 1548461) (lf 1548461)) (node (lf 680011) (lf 9933119508) (lf 680011) (lf 680011))) (node (node (lf 4899086345) (lf 3408159) (lf 1044926379995037734) (lf 4899086345)) (node (lf 8486322024707295297670) (lf 1080976073842098252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 8265060173910305767468) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 3539277) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943849737030778894) (lf 7527028265980833103888) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 117659824472116) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040680) (lf 7969885227341442498568) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 954862087049461892) (lf 3506557) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 94568469331996) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 139652204838996) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718439) (lf 675618014800035854) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1089541) (lf 1148555359906676926) (lf 8560172038198548529174) (lf 1089541)) (node (lf 1335331) (lf 1080958476085649452) (lf 1335331) (lf 1335331)) (node (lf 1564855) (lf 8264925063722461151272) (lf 1564855) (lf 1564855)) (node (lf 2056395) (lf 137998776270870) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3424553) (lf 14496235600) (lf 1006739467)) (node (lf 128104447402149) (lf 1135024766928781398) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964745) (lf 9372080991117006307372) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 639585919246123016) (lf 1925283) (lf 1925283))) (node (node (lf 10671480967) (lf 3424599) (lf 10671480967) (lf 10671480967)) (node (lf 7717953587) (lf 7822230214356251344912) (lf 7717953587) (lf 7717953587)) (node (lf 130856783528078) (lf 116560447045686) (lf 130856783528078) (lf 130856783528078)) (node (lf 1080992019110232232) (lf 81373255860236) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 118209782145159) (lf 819734301515366416) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 8855337961075482624028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 139654889193596) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 882783597659455502) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 108862657576996) (lf 11074117765)) (node (lf 125905692598437) (lf 1144009973803499566) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 112161460944936) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 137999850012710) (lf 16980386013) (lf 16980386013))) (node (node (lf 42333143965709) (lf 3359031) (lf 891820483728162884) (lf 42333143965709)) (node (lf 7181033515) (lf 1144046255204073539) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 112161863598126) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 8559964864919107715080) (lf 2007269) (lf 2007269))) (node (node (lf 9731956873) (lf 3309923) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 116557896908816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078722576) (lf 112163608428616) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175112365) (lf 6789140486433576091660) (lf 16175112365) (lf 16175112365))) (node (node (lf 5973155849) (lf 1135014318145765392) (lf 5973155849) (lf 5973155849)) (node (lf 499763) (lf 123155772080156) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 1044920334828765192) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 6789149498030877360148) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 9076770951952484466724) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 1135007172595253302) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 9372080988917983051816) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321431) (lf 16846225512) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3342661) (lf 8560262136579375169606) (lf 112711552868493)) (node (lf 1351112876580175884) (lf 7822122127965194256400) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 15772262603) (lf 8264961099116549947444) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 3277173) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 7526983236581629083676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438324271) (lf 7969876222341210996748) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478164980977407000588) (lf 10469531676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 7895990176750040891422) (lf 2056383) (lf 2056383)) (node (lf 5973385289) (lf 1130512367516958732) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 7969876226739257507860) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1335429) (lf 8389566525) (lf 101165136543766) (lf 1335429)) (node (lf 105014031999119) (lf 1008898681950502947) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 117658348077086) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 1130512368053829652) (lf 1827037) (lf 1827037))) (node (node (lf 110512261111943) (lf 3522847) (lf 130854232637496) (lf 110512261111943)) (node (lf 57727112241189) (lf 1135019269370642508) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 8265105209906579554348) (lf 14430036103) (lf 14430036103)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961448981879765196806) (lf 3293521) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015105872015) (lf 6420241635954756255760) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758931085) (lf 9371954894725486215220) (lf 13758931085) (lf 13758931085)) (node (lf 13282160193960214593576) (lf 972852292208951304) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2080563207) (lf 3408255) (lf 2080563207) (lf 2080563207)) (node (lf 105015777091735) (lf 95667980976156) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 131955757547606) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762366017710) (lf 90169483231246) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 4630585349) (lf 8523751521) (lf 9076689879462610255894) (lf 4630585349)) (node (lf 1368227) (lf 810743601377476654) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 8264952085320225423400) (lf 12819292335) (lf 12819292335)) (node (lf 6510321749) (lf 1130538756467507222) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3440941) (lf 16509747280) (lf 11476787339)) (node (lf 101716168319113) (lf 1080987068958376032) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 9371756733043346669614) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 7231790284410349322248) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 3277145) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 100065222246416) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 9298122883533751631926) (lf 62127843418185) (lf 62127843418185)) (node (lf 1925323) (lf 8781316788803793485836) (lf 1925323) (lf 1925323))) (node (node (lf 963870385950048390) (lf 918841536031588368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 7896125283639350624284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1130484879457419272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 6789077440436839301140) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 130852890460196) (lf 13221798021)) (node (lf 125906229502117) (lf 12080930868) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 8265105207707556298792) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 12348489755) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000833945388945089052676) (lf 3506487) (lf 9076689904751377694788) (lf 81000833945388945089052676)) (node (lf 11745452171) (lf 16913031292) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 8855401021365870575662) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 90169080578056) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3228009) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 117657408552976) (lf 134702591025331) (lf 134702591025331)) (node (lf 102158438002440724053245970) (lf 123158724870216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980418765) (lf 8560027917512914272268) (lf 16980418765) (lf 16980418765))) (node (node (lf 1261056277933637640) (lf 774708756574732316) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 516139) (lf 9298239962830412316700) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 1130538755527983112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980628) (lf 9932767252) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355786375) (lf 3277079) (lf 107763280150566) (lf 13355786375)) (node (lf 100617059377319) (lf 954873077803057219) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 95669054717996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587351) (lf 16846323828) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552966797) (lf 3260743) (lf 1098997064119550032) (lf 112711552966797)) (node (lf 103915460010125) (lf 9371648630159615164432) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8265042163909842763828) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 7231952413996934955016) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509573) (lf 3211639) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424645268) (lf 6346436651858344083484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 9298167931624653324364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203907735787) (lf 8560181039900245147660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312397) (lf 1144000075715338268) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 7822230222052832739358) (lf 1400987) (lf 1400987)) (node (lf 119311441764553) (lf 1130531059214909452) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 891794095449096212) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 130851950936086) (lf 1335431)) (node (lf 15100797085) (lf 13087604776) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 9298167906335885885470) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 1130538756333289492) (lf 1810587) (lf 1810587))) (node (node (lf 110512261177481) (lf 3309861) (lf 118760409858116) (lf 110512261177481)) (node (lf 31338833158153) (lf 14227767363) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 123156845821996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 138003205521488) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387271) (lf 3375445) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 8855211853688846254096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681615) (lf 9372080995515052818484) (lf 16040681615) (lf 16040681615)) (node (lf 132506789388489) (lf 1107960283043332104) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 47832447049751) (lf 98966985793588) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 8117540287063797563540) (lf 131956428636256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211025) (lf 8781388847497343172622) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 91270471270436) (lf 2483200005)) (node (lf 29140078370853) (lf 1008913530592428078) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 9371765736944066543656) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3408175) (lf 135255500439656) (lf 1155085)) (node (lf 828755251310133384) (lf 15033983072) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333810761) (lf 8855256906177794457646) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 8559955857719852957704) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 3318163) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 8855337954478412857360) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 9298167919530025418806) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517099) (lf 82472767504396) (lf 16980517099) (lf 16980517099))) (node (node (lf 3825393685) (lf 1080943082922860560) (lf 3825393685) (lf 3825393685)) (node (lf 3825655849) (lf 9371864809538799108124) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 16845438984) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415221) (lf 9076473705580984451092) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 8560118002699601379364) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 1144013272338382900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 123156577386536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9298167940976408625308) (lf 16845930564) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 112709673787531) (lf 3473723) (lf 1107993268392165444) (lf 112709673787531)) (node (lf 1417261) (lf 17047249022) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 123156980039726) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986815079) (lf 6789149491433807593480) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 131951059927056) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (node (lf 1135039063198040268) (lf 7969741114352389636108) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 253979) (lf 900805692213452828) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 92369580261406) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 738675560435449868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 134150351650836) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208417415) (lf 3473689) (lf 130853024677926) (lf 11208417415)) (node (lf 127005875314855) (lf 13422362691) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 8855247897879028072492) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 138001057972280) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980976582794) (lf 3408201) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 6715326490739862650896) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 8855355988668131672116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 8560117987306438590472) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 8264898035527627112476) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771155) (lf 139651667968076) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194343) (lf 8560262104693537964044) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832345229) (lf 1080953531370700830) (lf 14832345229) (lf 14832345229)) (node (lf 1548349) (lf 7527091324072197799966) (lf 1548349) (lf 1548349)) (node (lf 119311374647496) (lf 9530466318) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280234678) (lf 1098959680724140052) (lf 1144050111280234678) (lf 1144050111280234678)))))) (node (node (node (node (node (lf 90117) (lf 1007731) (lf 7231862349700968775702) (lf 90117)) (node (lf 10551960965571011592206) (lf 1135014319085289502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 7896125284738862252062) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 1130485979774369812) (lf 761931) (lf 761931))) (node (node (lf 1140924421) (lf 3490077) (lf 891803991053746214) (lf 1140924421)) (node (lf 8486322024707362447522) (lf 963882476215304259) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504384708614) (lf 109962706092076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101321433) (lf 1130522266879852612) (lf 15101321433) (lf 15101321433))) (node (node (lf 25839664226315) (lf 3440973) (lf 25839664226315) (lf 25839664226315)) (node (lf 11142328850567594852390) (lf 9297870661063897497616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249052438445024641036) (lf 116560312827956) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129454243881) (lf 9002893888271801679880) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 810733704834072708) (lf 3416479) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 7895981168451274506268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237829) (lf 9371954912317672259668) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718443) (lf 6051207674188580175886) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1335443) (lf 1148555360443678942) (lf 7305793441184017317910) (lf 1335443)) (node (lf 1843357) (lf 900827139401121836) (lf 1843357) (lf 1843357)) (node (lf 4228243487) (lf 7527046293573482151976) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 1130504671606538262) (lf 1728715) (lf 1728715))) (node (node (lf 900812294115631238) (lf 3260711) (lf 127556637229126) (lf 900812294115631238)) (node (lf 10920940896786378424328) (lf 14362632278) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 9372026947921477763116) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 76974940848136) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 3539285) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 95667175669776) (lf 1466419) (lf 1466419)) (node (lf 130856783528134) (lf 112162400469046) (lf 130856783528134) (lf 130856783528134)) (node (lf 1080992019110461608) (lf 7969633027961332547596) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 100615985488007) (lf 774698305241579536) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 9371765730346996776988) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 9372081019704308629600) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 118756785979406) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 9076545771971115532324) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 13087653934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 7822338313941447966760) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 891803996086911014) (lf 8389369885) (lf 8389369885))) (node (node (lf 24740152582149) (lf 3424565) (lf 891813886658396216) (lf 24740152582149)) (node (lf 1400875) (lf 16107724912) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 109962840309806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443580645) (lf 7305586267904576503816) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250834952) (lf 3514795) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 112159850332176) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 9372080996614564446262) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15772262573) (lf 9076473701182937939980) (lf 15772262573) (lf 15772262573))) (node (node (lf 3825377289) (lf 13087408144) (lf 3825377289) (lf 3825377289)) (node (lf 12416622761) (lf 8855401011470265925660) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 85221278613512) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 9002749779680795328532) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764852231) (lf 3375377) (lf 7969885242734605287460) (lf 4764852231)) (node (lf 25841275035655) (lf 12215148598) (lf 25841275035655) (lf 25841275035655)) (node (lf 125907840344261) (lf 9372026945722454507560) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604055) (lf 14496784472) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743109) (lf 3195205) (lf 1044943972181082182) (lf 95117487743109)) (node (lf 1351104630041640972) (lf 6420169578360718196752) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1044953874296242312) (lf 139649654702126) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 9372080975723843518480) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 8265096220299510841420) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135039062795190444) (lf 134149814779916) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1269899) (lf 963856087936163868) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 8264916051025648255006) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 9396248588) (lf 6510288983) (lf 6510288983)) (node (lf 13798732086116386390102) (lf 9002839851673342902292) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 8781388851895389683734) (lf 1106053)) (node (lf 12819095703) (lf 774711505823563816) (lf 12819095703) (lf 12819095703)) (node (lf 1548445) (lf 116558836432926) (lf 1548445) (lf 1548445)) (node (lf 1007699) (lf 16845537300) (lf 1007699) (lf 1007699))) (node (node (lf 4899282953) (lf 3440927) (lf 12348686392) (lf 4899282953)) (node (lf 1384489) (lf 13690830915) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 112161729380396) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 108862053679174) (lf 876645) (lf 876645))) (node (node (lf 9961376916589078724614) (lf 3178833) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 96218744414351) (lf 7895963147455695224848) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980237) (lf 8855446060660679245876) (lf 13758980237) (lf 13758980237)) (node (lf 108807456308923179341512744) (lf 8560181037701221892104) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 954862087519248516) (lf 3539325) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957911) (lf 9371720694350722990108) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 8855446079352376918102) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452463) (lf 8781325797102559870990) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 872488965) (lf 9408965512754617893054) (lf 9076680872263355498518) (lf 872488965)) (node (lf 303139) (lf 11544059948) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 95668786282536) (lf 1564847) (lf 1564847)) (node (lf 1663131) (lf 1130531059885998102) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3457321) (lf 15570108496) (lf 9597722763)) (node (lf 101716168335497) (lf 1144031961552699459) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 8264952088618760306734) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 5534689829625983565832) (lf 1990851) (lf 1990851))) (node (node (lf 11745222791) (lf 3473751) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 8264952072126085890064) (lf 12282405043) (lf 12282405043)) (node (lf 130856783495310) (lf 8265105215404137693238) (lf 130856783495310) (lf 130856783495310)) (node (lf 1080992018976014504) (lf 7231790286609372577804) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 819742003734659206) (lf 900799095143686160) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1269883) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 891790796914212878) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 11006509092) (lf 13221601413)) (node (lf 99517145063557) (lf 1144009971319988270) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 7896161319033439420456) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 1071947981182058534) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217707533) (lf 3408183) (lf 7969885260326791331908) (lf 42334217707533)) (node (lf 11745468587) (lf 1144046259834699888) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 9371864819434403758126) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876165) (lf 8781325793804024987656) (lf 1876165) (lf 1876165))) (node (node (lf 9731940489) (lf 3342691) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 9298113855443775946768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461164236816) (lf 9371864833728054919240) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980517069) (lf 7231862344203410636812) (lf 16980517069) (lf 16980517069))) (node (node (lf 1261038683465875464) (lf 1143993478645571600) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 499755) (lf 9298167905236374257692) (lf 499755) (lf 499755)) (node (lf 122609976533143) (lf 1130531058946473992) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 101165002326036) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 9003056033251550101540) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1144014371850010678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 6715398563727063498796) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843423) (lf 15973179502) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3162439) (lf 9002983994349209714758) (lf 95118293049477)) (node (lf 95119232770189) (lf 8264843985735028801552) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 100067638165556) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 130851011411976) (lf 16040927463) (lf 16040927463))) (node (node (lf 3557007381) (lf 3309941) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 8264852999531353325596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 8855401037858544992332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143666995246) (lf 8560172032700990390284) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10478164998020038606868) (lf 13087506460) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 8264925058224903012382) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 85221547048972) (lf 6510288969) (lf 6510288969)) (node (lf 135805995245751) (lf 8560172037099036901396) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1597573) (lf 14020088513050675216444) (lf 10066984982) (lf 1597573)) (node (lf 8191210140077751713934) (lf 1008898681950724136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 9371909846634584522782) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 1130531059751780372) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454789) (lf 3178789) (lf 135252279214136) (lf 92918464454789)) (node (lf 31338833174537) (lf 1144026466477916236) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503777927) (lf 117659287601196) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879698046982) (lf 3342673) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458746023) (lf 6715389541134645952528) (lf 131404458746023) (lf 131404458746023)) (node (lf 990904631520952460) (lf 131953475846196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132506789404873) (lf 1044909887320621064) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3691241495) (lf 3441023) (lf 3691241495) (lf 3691241495)) (node (lf 135802505339063) (lf 7527082315773431414812) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206549) (lf 138552827412566) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974385) (lf 7231862345302922264590) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409392645) (lf 8389533793) (lf 1044917583902015510) (lf 1409392645)) (node (lf 1400995) (lf 819750800632234030) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 98967321215016) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 747687708499165220) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3457325) (lf 127557845188696) (lf 13624270987)) (node (lf 128105521160357) (lf 15033172003) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 7527091332868290822190) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 7305577260705321746440) (lf 1876069) (lf 1876069))) (node (node (lf 9346855575561) (lf 3359067) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 7527172381168909221904) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 9371909859828724056118) (lf 44535388905489) (lf 44535388905489)) (node (lf 1925291) (lf 9002677717688710758412) (lf 1925291) (lf 1925291))) (node (node (lf 963870386419851398) (lf 954842291477438480) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1515577) (lf 8265060165114212745244) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 698140414741495816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 7231799298206673846292) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 134151425392676) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 12080144436) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 117659019165736) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 12349300792) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 972885277557784644) (lf 81000834017446539126980612)) (node (lf 15772016811) (lf 17046683683) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 117659421818926) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845))) (node (node (lf 82814444134824463330082835) (lf 3260777) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 123154966773776) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 9298167929425630068808) (lf 14430150867) (lf 14430150867)) (node (lf 16980418733) (lf 8781388846397831544844) (lf 16980418733) (lf 16980418733))) (node (node (lf 1261056277933621256) (lf 783712101566103580) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1007679) (lf 138548935098396) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571222) (lf 698136016963354636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 118757188632596) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 11140726822) (lf 10134610055)) (node (lf 96218610196615) (lf 963880277192015939) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 7379508371979579588652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 16510050422) (lf 14967038111) (lf 14967038111))) (node (node (lf 6346382602072256233604) (lf 3293511) (lf 1099005860212703312) (lf 6346382602072256233604)) (node (lf 12684992677) (lf 6198817656675055681552) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 109963242962996) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577847527) (lf 7305739390291907379208) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 6641584557038233780252) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 9371954907919625748556) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194347) (lf 972854491232206860) (lf 16175194347) (lf 16175194347))) (node (node (lf 12684861589) (lf 900809546275553310) (lf 12684861589) (lf 12684861589)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 1130538755796418572) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 7969885233938512265236) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1597575) (lf 8523800687) (lf 135249997512726) (lf 1597575)) (node (lf 1302673) (lf 1134999476013858856) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 9371954882630858309662) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027))) (node (node (lf 756683911430455428) (lf 3326245) (lf 127556503011396) (lf 756683911430455428)) (node (lf 57728185999397) (lf 14228676692) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 9298167914032467279916) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 127553751547984) (lf 1876131) (lf 1876131))) (node (node (lf 9731956871) (lf 3391829) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 94567664025616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040845511) (lf 8855337975369133785142) (lf 16040845511) (lf 16040845511)) (node (lf 132506789388457) (lf 8560262102494514708488) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84023517546408279781031942) (lf 109962102112323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 9297969746852769595420) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 9298240000213807661152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161873) (lf 91268994875406) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 29140078338053) (lf 1080959579020197934) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325151) (lf 7527172394363048755240) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 1130531060825522212) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740152582155) (lf 3457327) (lf 135255903092846) (lf 24740152582155)) (node (lf 1044936279962468516) (lf 1135030262339436640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852041) (lf 100067235512366) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 9076464691784659927048) (lf 7852564549) (lf 7852564549))) (node (node (lf 1224988445433233416) (lf 3375457) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 109960827043856) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 9371954895824997842998) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175161549) (lf 7231799293808627335180) (lf 16175161549) (lf 16175161549))) (node (node (lf 5972877333) (lf 1080971122617221136) (lf 5972877333) (lf 5972877333)) (node (lf 3825639465) (lf 8265096193911231774748) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 882790748243132424) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329300533) (lf 90169885884436) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 7305793448880598712356) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 900819991971561526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9298167911833444024360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 13288824902) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3506491) (lf 8560262135479863541828) (lf 95118293049483)) (node (lf 24741897609229) (lf 1144052852273938499) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 9298167915131978907694) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274567) (lf 747672310303211528) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 3260783) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 9298239956233342550032) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9372026963314640552008) (lf 14430134419) (lf 14430134419)) (node (lf 1135039063198040236) (lf 101164465455116) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 221203) (lf 918820090991370268) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 6641602572536254922782) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 1130493675819008012) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 7231952420594004721684) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 134151559610406) (lf 13355901063)) (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858498) (lf 98967589650476) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843297) (lf 1130538758749208632) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 3424585) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 25841409253391) (lf 7379409277394614468624) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458500) (lf 112162266251316) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 8855193845887406506012) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307530389) (lf 8265105231896812109908) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192058031) (lf 8781623033578455236620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506572181645) (lf 10940039198) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 8264961087021922041886) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687688) (lf 16845488142) (lf 123159866687688) (lf 123159866687688)) (node (lf 1112522164304265398) (lf 9002983966861419020308) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 90119) (lf 1007723) (lf 7305649325995941199894) (lf 90119)) (node (lf 10551960982613777399830) (lf 1144003926154002462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 8265060166213724373022) (lf 8389107741) (lf 8389107741)) (node (lf 1007709) (lf 1130494775867523092) (lf 1007709) (lf 1007709))) (node (node (lf 2751537157) (lf 3522845) (lf 8560181054193896308774) (lf 2751537157)) (node (lf 8486285992611741450374) (lf 1080976071694614604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 7822338316140471222316) (lf 14430052551) (lf 14430052551)) (node (lf 15101305049) (lf 1044942876092203076) (lf 15101305049) (lf 15101305049))) (node (node (lf 25839664226311) (lf 3457357) (lf 25839664226311) (lf 25839664226311)) (node (lf 11142328850567594852366) (lf 9371657637358869921808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249052440094493409292) (lf 9298113875234985246772) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129453998121) (lf 9076680864566774104072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954848892909928580) (lf 3441021) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 8264916049926136627228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007239381) (lf 131955623329876) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773485231) (lf 82472901722126) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1597587) (lf 1148555360443678910) (lf 882787995705966614) (lf 1597587)) (node (lf 1843345) (lf 918828887084392492) (lf 1843345) (lf 1843345)) (node (lf 8523341871) (lf 8264916056523206393896) (lf 8523341871) (lf 8523341871)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403))) (node (node (lf 900812294115631236) (lf 3309863) (lf 134153707094086) (lf 900812294115631236)) (node (lf 101716168335525) (lf 14362001475) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453641) (lf 138550008840236) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 630578719991365640) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 3359063) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 9371729694952907980816) (lf 3691421747) (lf 3691421747)) (node (lf 122059348295822) (lf 9371864823832450269238) (lf 122059348295822) (lf 122059348295822)) (node (lf 8855486620552901755048) (lf 5534689831825006821388) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118208171532423) (lf 810737552788455440) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 7527172387765978988572) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 138554572243056) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 127552879132686) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221568645) (lf 3326211) (lf 101166076067876) (lf 13221568645)) (node (lf 99517413531813) (lf 1135002771931029550) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 8265060171711282511912) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045))) (node (node (lf 42332338626565) (lf 3473717) (lf 1044936275599687736) (lf 42332338626565)) (node (lf 3154485291) (lf 1135039055815114819) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 8265060175009817395246) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 675614716265152520) (lf 15638241477) (lf 15638241477))) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 9371864802941729341456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644407632368042000) (lf 7822338331533634011208) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980517093) (lf 6125057699778824273932) (lf 16980517093) (lf 16980517093))) (node (node (lf 5972860937) (lf 1134996725959720976) (lf 5972860937) (lf 5972860937)) (node (lf 101717040857256) (lf 117658213859356) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804250415255) (lf 137997836746760) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 9076536755975767752724) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617434119) (lf 3408145) (lf 8560181053094384680996) (lf 2617434119)) (node (lf 30239724199943) (lf 12214362166) (lf 30239724199943) (lf 30239724199943)) (node (lf 112713432342661) (lf 138549740404776) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 16846094424) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787525) (lf 3227973) (lf 1098987168514834502) (lf 112709673787525)) (node (lf 1351112876580225036) (lf 6641530507245635469328) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 9127460872) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946329107) (lf 3178869) (lf 1946329107) (lf 1946329107)) (node (lf 134702322458773) (lf 6346391615862070296604) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 116561923440716) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999))) (node (node (lf 1286173) (lf 1080949679992627228) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 8855211861385427648542) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 16845471756) (lf 5973401673) (lf 5973401673)) (node (lf 13798700558169410289718) (lf 7305793440084505690132) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 91269531746326) (lf 1138821)) (node (lf 14966579351) (lf 810740302842593320) (lf 14966579351) (lf 14966579351)) (node (lf 2072765) (lf 8265105202209998159902) (lf 2072765) (lf 2072765)) (node (lf 679963) (lf 1130504671472320532) (lf 679963) (lf 679963))) (node (node (lf 79791760605864921497911300) (lf 3473695) (lf 118759604551736) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 13691805772) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 9371864818334892130348) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 138001997496390) (lf 942181) (lf 942181))) (node (node (lf 9961448974183116652550) (lf 3211601) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971431) (lf 8264898028930557345808) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738501) (lf 123157382692916) (lf 14832738501) (lf 14832738501)) (node (lf 13282128667113555558440) (lf 9002902895471056437256) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 6715398554930970476572) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 123159664394326) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040911023) (lf 9076473702282449567758) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409359877) (lf 8523849841) (lf 891795194960723990) (lf 1409359877)) (node (lf 319523) (lf 11543273516) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 7527082322370501181480) (lf 1564831) (lf 1564831)) (node (lf 9224371956932425629850) (lf 1130537656955863062) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3375405) (lf 15972810832) (lf 11476770955)) (node (lf 128105521160359) (lf 1144031966183538774) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 8855247898978539700270) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 81372987424776) (lf 1990819) (lf 1990819))) (node (node (lf 11745353871) (lf 3539287) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 98965710602256) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 8855401025763917086774) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227))) (node (node (lf 963857191810515078) (lf 900827137522073616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 9371846795140289593372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 698134917183275016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1044913185855504398) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 118758262374436) (lf 11074183301)) (node (lf 125906229469349) (lf 954862087988478004) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 8265096200508301541416) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 1130534359494672422) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932933) (lf 3424567) (lf 8560181070686570725444) (lf 42333143932933)) (node (lf 11611234443) (lf 16912769148) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 8265096203806836424750) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 9076473698983914684424) (lf 1876133) (lf 1876133))) (node (node (lf 79724123619464) (lf 3178857) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 9371900831738748370960) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 116561655005256) (lf 1728595) (lf 1728595)) (node (lf 16980517037) (lf 7305649320498383061004) (lf 16980517037) (lf 16980517037))) (node (node (lf 1261056275651919880) (lf 711654507528044572) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1007677) (lf 9371954881531346681884) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 107762072190996) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 9076870031144286797860) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 918844280247222339) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311429) (lf 7895990184446622285868) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114603743) (lf 16846274670) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479093893) (lf 3211591) (lf 9003056051943247773766) (lf 112710479093893)) (node (lf 11611234469) (lf 8855139796094808195088) (lf 11611234469) (lf 11611234469)) (node (lf 1925323) (lf 9371765743541136310324) (lf 1925323) (lf 1925323)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704491029) (lf 3342709) (lf 5704491029) (lf 5704491029)) (node (lf 9002839869819446395028) (lf 8855148809891132719132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 117661435084876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584177088541573166) (lf 891789697402585100) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10478164998020038606860) (lf 1134996726765027356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 8855220868584682405918) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438565960) (lf 137998105182220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323415) (lf 9002893894868871446548) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1138823) (lf 16980549853) (lf 118757322850326) (lf 1138823)) (node (lf 10671595665) (lf 1008913530189774888) (lf 10671595665) (lf 10671595665)) (node (lf 12684992669) (lf 8855446048566051340318) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1098963531162615828) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499205) (lf 3195173) (lf 108864805060676) (lf 110510650499205)) (node (lf 57728185999399) (lf 1144026463994478659) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925349) (lf 1130534361642156102) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387275) (lf 3277139) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 7822194185559232315408) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 138550545711156) (lf 16040681671) (lf 16040681671)) (node (lf 132506789404841) (lf 1071931485487497224) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5838725143) (lf 3506559) (lf 5838725143) (lf 5838725143)) (node (lf 101717107859607) (lf 7822230220953321111580) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 139652339056726) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211049) (lf 7969732108252646506510) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 2483134469) (lf 1729451534465237088) (lf 1107967979624726550) (lf 2483134469)) (node (lf 1466531) (lf 900827139535339566) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 8264961092519480180776) (lf 17114325175) (lf 17114325175)) (node (lf 8389402717) (lf 11007123492) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624500363) (lf 3506477) (lf 134154915053656) (lf 13624500363)) (node (lf 128104447385737) (lf 15033720928) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 7896026214343152943150) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 666607517010395144) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898509) (lf 3391835) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308920467) (lf 7896107262643771342864) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 8855446061760190873654) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 9076464693983683182604) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551422750854) (lf 963849490866397200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 112160655638556) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 1130485978969063432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056519836713138) (lf 675621313334919188) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1105927) (lf 3293449) (lf 135250937036836) (lf 1105927)) (node (lf 6641602578041397330052) (lf 13087703092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 9371909852132142661672) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 16845832248) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720907) (lf 3391803) (lf 1044942872669454404) (lf 86321394720907)) (node (lf 15771984011) (lf 17046986878) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 9371909855430677545006) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 9298167898639304491024) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 9371954905720602493000) (lf 16309199059) (lf 16309199059)) (node (lf 15369609389) (lf 9076536751577721241612) (lf 15369609389) (lf 15369609389))) (node (node (lf 1269787) (lf 810737553593761820) (lf 1269787) (lf 1269787)) (node (lf 417835) (lf 139648446742556) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 1130481581190922252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513849524) (lf 127553281785876) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 118758396592166) (lf 11208351879)) (node (lf 127005338443943) (lf 1080973869248479299) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 7822230229749414133804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2089183) (lf 16846340214) (lf 2089183) (lf 2089183))) (node (node (lf 7526974222789667537028) (lf 3342663) (lf 9003056061838852423768) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 6346391609265000529936) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921869) (lf 7822338320538517733428) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 828737103596027912) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626131) (lf 3277175) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 7527028272577902870556) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 131955086458956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 1044912086343876620) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14832345237) (lf 900806791725080606) (lf 14832345237) (lf 14832345237)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 123709622493385) (lf 747682759824424974) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365782) (lf 8560181044298291658772) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1204363) (lf 8523800639) (lf 7231952421693516349462) (lf 1204363)) (node (lf 15100797073) (lf 810742501865848876) (lf 15100797073) (lf 15100797073)) (node (lf 4228309039) (lf 131951999451166) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 10403102742) (lf 1827019) (lf 1827019))) (node (node (lf 900799099506311300) (lf 3162407) (lf 134153572876356) (lf 900799099506311300)) (node (lf 57727112224777) (lf 1135023662652096579) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9371954890327439704108) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 138004279394384) (lf 1925351) (lf 1925351))) (node (node (lf 10671497359) (lf 3424597) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176664260750) (lf 9371720687753653223440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14966907023) (lf 109963377180726) (lf 14966907023) (lf 14966907023)) (node (lf 128108474212521) (lf 9003056017858387312648) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985488019) (lf 702640711203520528) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418983) (lf 7896026204447548293148) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 9372026976508780085344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662138960) (lf 101164599672846) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 7231871364596804927524) (lf 4630814725)) (node (lf 55528894341157) (lf 1080959575597277230) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564857) (lf 109962437656616) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 11141341222) (lf 6241820701) (lf 6241820701))) (node (node (lf 42332338626571) (lf 3506479) (lf 7305793459875714990136) (lf 42332338626571)) (node (lf 1044928033423917192) (lf 1135030264486920288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 9371765740242601426990) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 82472499068936) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389073414974177288) (lf 3408225) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 7822338300747308433424) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 131953610063926) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175161517) (lf 7305586270103599759372) (lf 16175161517) (lf 16175161517))) (node (node (lf 3825393673) (lf 9663963152) (lf 3825393673) (lf 3825393673)) (node (lf 12416639157) (lf 8855392004271011168284) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881991) (lf 1130511267736879112) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329169461) (lf 6789140490831622602772) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 7969876235535350530084) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 963870381587324982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9371954888128416448552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 16845946950) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 3350935) (lf 9002983993249698086980) (lf 112710479093899)) (node (lf 33538124849165) (lf 1144052856904466556) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044945627757707400) (lf 9371954891426951331886) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 9372026932528314974224) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 138551887888456) (lf 16309182611) (lf 16309182611)) (node (lf 1080992568731861164) (lf 9395896332) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1286299) (lf 918841536836894748) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 7527046288075924013086) (lf 1548459) (lf 1548459)) (node (lf 53332287348821) (lf 747682759690207244) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 828743700665794580) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 135251071254566) (lf 13356032135)) (node (lf 127005875364007) (lf 1135017065582231619) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664485213765386246) (lf 9371756731943835041836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510321745) (lf 1130512371275055172) (lf 6510321745) (lf 6510321745))) (node (node (lf 7527046286980976582788) (lf 3457353) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049810447) (lf 7526983229984559317008) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 9298077846437966217268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 882780299124572168) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 92369446043676) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 8855401042256591503444) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114734831) (lf 9076770938758344933388) (lf 17114734831) (lf 17114734831))) (node (node (lf 8117414155484147122316) (lf 10603749406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 8855256897381701435422) (lf 4094074909) (lf 4094074909)) (node (lf 123159866671304) (lf 85221681266702) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050110474928310) (lf 9076770943156391444500) (lf 1144050110474928310) (lf 1144050110474928310)))))) (node (node (node (node (node (lf 548871) (lf 2072827) (lf 7969732112650693017622) (lf 548871)) (node (lf 10551960982613777399822) (lf 1144001175226966046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548469) (lf 8855355976573503766558) (lf 1548469) (lf 1548469)) (node (lf 778315) (lf 10403086356) (lf 778315) (lf 778315))) (node (node (lf 2751602697) (lf 3359007) (lf 972868784883367974) (lf 2751602697)) (node (lf 8486322021408760414342) (lf 1080976068271767619) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 7896125292435443646508) (lf 15503794375) (lf 15503794375)) (node (lf 123709958095064) (lf 1130531062973005892) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 25840603766799) (lf 3490125) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594819598) (lf 6346436645261274316816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980293) (lf 8265105214304626065460) (lf 13758980293) (lf 13758980293)) (node (lf 13282160193960349040712) (lf 891787498379329544) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087519248530) (lf 3473789) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407757334) (lf 8855211860285916020764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237781) (lf 138552693194836) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040943791) (lf 6789077437138304417806) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443547838) (lf 7969876227838769135638) (lf 7158066364012550996100)) (node (lf 123155906789520) (lf 963864884029186092) (lf 123155906789520) (lf 123155906789520)) (node (lf 8523341855) (lf 94569274638376) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 1130512368188047382) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 3326247) (lf 135253218738246) (lf 1138699)) (node (lf 92919941079177) (lf 1135024762163740739) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745223) (lf 139649520484396) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 78074452492296) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3408215) (lf 96217938911367) (lf 96217938911367)) (node (lf 3557187603) (lf 7527082309176361648144) (lf 3557187603) (lf 3557187603)) (node (lf 130855441318030) (lf 8265096208204882935862) (lf 130855441318030) (lf 130855441318030)) (node (lf 1049465172316979368) (lf 6051198665889813790732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782210711) (lf 810727102260609040) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 8265042150715703230492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 139654083887216) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679251) (lf 134149948997646) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 107763145932836) (lf 10000375941)) (node (lf 95119098552453) (lf 1135014320159031342) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 8855355982071061905448) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 91269867634726) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3506485) (lf 1098979471933440056) (lf 24740957921293)) (node (lf 3020251147) (lf 1135039060579942512) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 8855355985369596788782) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 7969669054559328321544) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956877) (lf 3195235) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 8855391997673941401616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716465226405969936) (lf 8855355999663247949896) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175112397) (lf 90169349013516) (lf 16175112397) (lf 16175112397))) (node (node (lf 5973155861) (lf 1134986279256612880) (lf 5973155861) (lf 5973155861)) (node (lf 516157) (lf 8855446047466539712540) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 1130522262853320712) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 91269397528596) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4764917767) (lf 3440913) (lf 8560262117887677497380) (lf 4764917767)) (node (lf 56628540203047) (lf 13087719478) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 139649252048936) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 15570526312) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479126669) (lf 3293509) (lf 1107994367903793222) (lf 112710479126669)) (node (lf 11068316684945203691532) (lf 6715317483540607893520) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679563) (lf 7896026217641687826484) (lf 1679563) (lf 1679563)) (node (lf 7986798631) (lf 118756383326216) (lf 7986798631) (lf 7986798631))) (node (node (lf 5704425491) (lf 3195253) (lf 5704425491) (lf 5704425491)) (node (lf 6936804533563976614036) (lf 6715326497336932417564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 9298113888429124780108) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574767) (lf 882782498147827724) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478020865789331144716) (lf 10940022812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 94568603549726) (lf 1564827) (lf 1564827)) (node (lf 6510288981) (lf 1130504670935449612) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421719) (lf 882786896194338836) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 7231871356900223533078) (lf 1204357)) (node (lf 12819095695) (lf 900812295390167080) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 8855401012569777553438) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 1130511268542185492) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499207) (lf 3490079) (lf 127555697705016) (lf 110510650499207)) (node (lf 22542605918217) (lf 1135019264605519939) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 116559775957036) (lf 15503909063) (lf 15503909063)) (node (lf 876647) (lf 1130522267014070342) (lf 876647) (lf 876647))) (node (node (lf 9961448981879765196810) (lf 3244369) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 131403384971407) (lf 92368640737296) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 9298167918430513791028) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160193960348811304) (lf 9076689871766028861448) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2080563219) (lf 3383707) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091751) (lf 8264925057125391384604) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 9298167937122211463254) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114718383) (lf 6125057700878335901710) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 2483101701) (lf 8523849825) (lf 8560181045397803286550) (lf 2483101701)) (node (lf 1351843) (lf 13087637548) (lf 1351843) (lf 1351843)) (node (lf 2089151) (lf 7822230227550390878248) (lf 2089151) (lf 2089151)) (node (lf 1810525) (lf 1107970730551590934) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3391789) (lf 16375513168) (lf 13624254603)) (node (lf 128104447402121) (lf 1080987066810892384) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 98967723868206) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 6789068426640514777096) (lf 1597603) (lf 1597603))) (node (node (lf 6420178585566483398790) (lf 3211609) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 7379517363785671557136) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 117659958689846) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958123) (lf 7969660049559096819724) (lf 1958123) (lf 1958123))) (node (node (lf 963870386419851410) (lf 918813493921603600) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 7822338307344378200092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 698136016694919176) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 82473304375316) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 127554355527716) (lf 13221666949)) (node (lf 99517413499013) (lf 1080962877555081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1130537658029604902) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3473719) (lf 9002902928456405270596) (lf 42334217805837)) (node (lf 15772000427) (lf 16912449603) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 116559910174766) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 6125057697579801018376) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 8265105194513416765456) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 117661166649416) (lf 5839167571) (lf 5839167571)) (node (lf 16174915757) (lf 7969732107153134878732) (lf 16174915757) (lf 16174915757))) (node (node (lf 1261056277933637652) (lf 756694358065217564) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516147) (lf 131951865233436) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 1130537656016338952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 108861583835156) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208302727) (lf 3358995) (lf 101166210285606) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 8264925065921484406828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827031) (lf 16375832692) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835717) (lf 3227975) (lf 1044953867785797712) (lf 112711552835717)) (node (lf 11611234445) (lf 85771570872336) (lf 11611234445) (lf 11611234445)) (node (lf 1663115) (lf 7527172400960118521908) (lf 1663115) (lf 1663115)) (node (lf 15638257863) (lf 135249057988616) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704687637) (lf 3162487) (lf 5704687637) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 86871887822876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 123158993305676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541540398) (lf 7969885229540465754124) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 85837127663780156267462668) (lf 1134992876326379548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 95668115193886) (lf 2056371) (lf 2056371)) (node (lf 123709622509781) (lf 972854493581082636) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323383) (lf 9076680871163843870740) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1204359) (lf 1139548161054572732) (lf 127553416003606) (lf 1204359)) (node (lf 1302685) (lf 11275624488) (lf 1302685) (lf 1302685)) (node (lf 16980091053) (lf 123155906297886) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413))) (node (node (lf 110512261111941) (lf 3260709) (lf 13153992772) (lf 110512261111941)) (node (lf 57727112241161) (lf 14228414548) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1130538759688732742) (lf 1990885) (lf 1990885))) (node (node (lf 9731956875) (lf 3342675) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 8264916043329066860560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13624729743) (lf 139650057355316) (lf 13624729743) (lf 13624729743)) (node (lf 128108608430249) (lf 1098953083654373384) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838921751) (lf 3277185) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 8264952078723155656732) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 9372081014206750490710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 8560027918612425900046) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 9076770944255903072278) (lf 4630618117)) (node (lf 1351717) (lf 963865983540813870) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 100066832859176) (lf 12819226783) (lf 12819226783)) (node (lf 6510321693) (lf 16845668388) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 130857453863016) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 15033172035) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 8264961095818015064110) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 7969660047360073564168) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3539291) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 8265042144118633463824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 123157516910646) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943787) (lf 6051207673089068548108) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675913) (lf 1080953530431176720) (lf 1543675913) (lf 1543675913)) (node (lf 3825655861) (lf 9298077833243826683932) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 10402988040) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 7969669061156398088212) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 7231952429390097743908) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 1135006073083625524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 8855446054063609479208) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980353181) (lf 13154607172) (lf 16980353181) (lf 16980353181))) (node (node (lf 95117487743115) (lf 3440955) (lf 1098986069003206724) (lf 95117487743115)) (node (lf 8633859947400709554314) (lf 17046683715) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 8855446057362144362542) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 9371954874934276915216) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 131954818023496) (lf 14295916691) (lf 14295916691)) (node (lf 16980222125) (lf 91268860657676) (lf 16980222125) (lf 16980222125))) (node (node (lf 237595) (lf 900809546141335580) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 8264898036627138740254) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061472918) (lf 1130484879725854732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 130851816718356) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 127554489745446) (lf 13355835527)) (node (lf 100616656707719) (lf 1080973874818842696) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 8264952087519248678956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826975) (lf 1130512370469748792) (lf 1826975) (lf 1826975))) (node (node (lf 7527046280383705464964) (lf 3375433) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 6420178585559972954128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 8265060178308352278580) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 7969822176946659196936) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 3342711) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 7822176177757792567324) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307530437) (lf 138552156323916) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735783) (lf 1098955282677628940) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12684861581) (lf 900827138461597726) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150015983770) (lf 7379517371482252951582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123159866687700) (lf 10403037198) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280365750) (lf 1044916484390387732) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 828744800177422358) (lf 1335435)) (node (lf 1843359) (lf 900814494413422636) (lf 1843359) (lf 1843359)) (node (lf 4228309023) (lf 138549069316126) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 10067337238) (lf 2056415) (lf 2056415))) (node (node (lf 7379454313395251101828) (lf 3211559) (lf 13288210502) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 1144030862041055299) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 131952938975276) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 1130531064315183192) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 3473749) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 8264925050528321617936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040648847) (lf 7896125297933001785398) (lf 16040648847) (lf 16040648847)) (node (lf 132506789159081) (lf 6051171644292049518604) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118208171532435) (lf 711647910458277904) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 8264961085922410414108) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 138553498501216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 107761669537806) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 7305658340891777351716) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 11678277678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548473) (lf 9298059825442386935848) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 16845684774) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957888523) (lf 3375413) (lf 882806687403638840) (lf 24740957888523)) (node (lf 1044936279962468488) (lf 1144037463741677664) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 7527172397661583638574) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 6789077433839769534472) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023080250851340) (lf 3440993) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 8265060158517142978576) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 138550679928886) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980467917) (lf 675616915288408076) (lf 16980467917) (lf 16980467917))) (node (node (lf 5972877321) (lf 10939924496) (lf 5972877321) (lf 5972877321)) (node (lf 101717107974313) (lf 116558702215196) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881943) (lf 891797947497889800) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101522781798452) (lf 7231862348601457147924) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 8560172045895129923620) (lf 1543626759)) (node (lf 1368103) (lf 1008906383028650038) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 131952670539816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523620447) (lf 1269840) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835723) (lf 3547567) (lf 9003056050843736145988) (lf 112711552835723)) (node (lf 11068316684945203691532) (lf 5829873768000938803216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 131953073193006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 101164197019656) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161436819) (lf 3342703) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 138548129792016) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 139651399532616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135039063197843628) (lf 118756651761676) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1302683) (lf 954852741669879836) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 7822194193255813709854) (lf 1548443) (lf 1548443)) (node (lf 48934106603593) (lf 1130494775330652172) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260759) (lf 7969822183543728963604) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 8560118003799113007142) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 1144024264971190339) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736542807803314182) (lf 8264961094718503436332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6510288977) (lf 107762542051396) (lf 6510288977) (lf 6510288977))) (node (node (lf 1171471) (lf 3375437) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 8264852992934283558928) (lf 61026049777679) (lf 61026049777679)) (node (lf 12248998395249496195084) (lf 8265096207105371308084) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9076870068535266164902) (lf 7969876220142187741192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 6420241642551826022428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 117661971955796) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735727) (lf 6051198666989325418510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302559) (lf 13087522846) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 100066161770526) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 137998239399950) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 6125057705276382412822) (lf 1024123) (lf 1024123)))))))
set_option maxRecDepth 524288 in
private def p43430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24f4340527189a211d2937c445045a1ba4136848106e6168c3fd526d91e6498c135526b83e2011c4145269888a1b942d28480a4cf44bc47652658ff21fec3798504a4c724e44525261a41623822dfc6a50f2116ee2df85bb0c59497e386925d88fe496e8de894ca4b31a943e8525788861aec2b1845ca38b237447a847e88fb111423e45d7889a13248e245d58baa186c2eb52558aa6174a929c7a90d9e1ac2928c56508b9493e2fe84850bed49363678589238d44262259108a497011c0f891f6a4930df489652478dca16ac2405245841a485242ac93910a9490e03680a0875f1be40388494875b0eb41f183aea48300fc0a29200a47f1b0c39351af845646ba91ec7d1065e1d8a896c22d225948ee0218071014148e60d881af001e047404e5237845a0ddc14a826d23aa1c3a91ac8a110bf25cc42f52338b861252918c00f001606aa917c00b035944b636e806504d921c64ae887086e30adc26b80a286db0dc41ed836c92e319bc24285ce928f01f489647e38d221f8c4a3897d12e144ee21c913aa45b185c3088435104d06ce01f809b002a03da0d7c1b3002e06ba915c22f00920952914c4e70a491f6e0aa81828fab1ef45df47638fb61a5c3ea475f8ec61a543af48b392c622ca913c52b0a4602cc09752258db61c32911c2c506094886369825ca43f15fc316521d815603ca90dc7a90d9e1f4a1c9c393071a0fda144c433086e0a2290cc431074d485e3568026a42b05540d652138d26484634a8790a41f032c5d9520d91ba255a890c6cb2241482e4bd88eb08fd420e36d86dd210548260aa8188a40f05fc1b552058e5e1d82901c0ab025d480605580f68ffb1ea43eb47f98ff21a7c3fe51ff846247f637d8288a3f710ac8a051f98896191432384769327264c466c979119947de05580f4a3eb078c0ee80f4a3e715543da51f191da259e4be8966a3df08cc1668026a3a301748e851ed86ee09b28f5c0190d6147a6374847f888a11fa4b4c44500d2120244bc89712ba25a28f3c32b07ed47960278184a3c708c437b86b0a3c3441c42751df8cd614928eec2ab0dee01bc14251db80d646aa8ecc577238d475e4be8850a3ab441c4a64911927224428e9d1bd12154746222847f239f0234475897b109d473625e84a31b81472e1658316930b261448ec979123947260978524a38f112c26991c5808a11d28e1c6b110161ebc31651c189a21c828dfc6eb0e45116e221845a88f7111423d51bd92f623aa8ddc6190c56144a11fc22b047d46e6036809ca363202c8d851b786a20fda8dac4430d6e12bc22d51b385960fda8d8c7ab0c5946be19e86b9007209028d6c6b709661c328d5c2cb016204ba8d4c7cd102d20a60aa818481fb19e421d882881f303e400680fca34f14dc09f51a58c9a118428951a3901219c43f88826a343076420f81930409467e3e487c30d614676404842f0cda209c379840d0c921cbc0c545058cda466a27fc4ff0c0614128cdc809085e20a22d8c5b12333212444551979b3246564168da09077306c4168c148317201c40b87a90d921ac20c3c187001e062a052c22f00861b441ae82b104b5028e052800b014520e6004883b1071464e49f887792f221da8c8c4391055463e362846ea31b08c41ca82ad050d462e35c823ea31310d441251878b8212522bec57d0b1e18b28c2c0b1061604ba8c1c7e50d1a1c328b0c6c30e45001e003800122c1460619983f6a2ff0cac1d4517b841245ec097517d809e06228bdc01d035945e626587a0a2bf07748af5177a1f22ed40658b88a2eb05540d8482b901220aa8b9c44b045e014401351718aa618b28b7c6cb0a1a11ba8b6c6cb0a1a11da4b5c64d0c59210e421896aa2d71b4c0288472a2d324e44735167841206ac00e812e912b25f444a51658f521fea8b1c15707ed226e0aa804d06ca0622423c847113502de0f180b6a2c31adc386912308b92e1e06480cb170d24c64ae8930a2bf18b41f081fca1771b5c36c90baa2bb1bd437e8318a2b7191c8a2c4e70a253286418882f1941221e8a28886a2b32024414515790120a2437b86fb1055455637d8286a2a71e3c8a4515184620a228a7c407088145360ad81aaa29705540d5514989ce14a28a3c12d063945164c7893aa28705f40bb8026a2830b2c18e513f8c9a166289ec3b3088144ee40486750f1e20a289cc2310dfa0a2289bc409088144d63d487d0a26744cc6cd874f193544ce3a58757192d44c63238512a25f25f4471512d8dfa0a1a895c93b124b263c492492990d624f2457c983115d21264248928a253239c49c8898925f238c4be892ea24f230c4bc887e904b20244125125800e000435b845b0e1a448e471897d129d4486397875aa23f230c4bc8984a23b0b2c18c472b8b0218b2394c7290d261caa88dd0ff13112fde37987f692c3109c5fb484b9096258288cc233046a0fda43ec84b10d204fa435c98310f92136426886aa22f091420782f69183260c4605115889e114431651138a9e16c2888c34d2219443e195910d8596103c1fb510b83ae190c0f551098d9e11d2883c97b113922ee4b188ba916f263c45b510582aa009a881c5530b3526064c18980a203263c443488f9286223a4c6c98f131943fe4268882a1fb075c06381ed027e43ee43e898310c943e687c8c8b01922c6a87cc0c7019e2d0a87bc4ed0a45) (q (ReplayFast.packedGroup 6 0x48da4c7c40121f9260e023933492fb1b84936497b80e6459a4bcc07322f525d6118915692e7100c172496380f24caa4aec4a7260d252e2259252929301a4923494380d24b7249cc22b231524de40391a8926b467428249218d8a47020f5c1d703d508060ec8200840f076410348138ffe204a121c22b04850906115824083db075c0f641ef83ae07ba0f3c1d703cd07a60eb81e888af110c22b44598886116222fc44308bd08160ec820484070764101426f845a09ba240c445090109ae116826a84d308b4134481f9002207a241c4450905237e25992509123237c448488591be2212436c8df10d9241e4a1892091bb250c483484591ba2112430c8dd10c1215e46e8856908324e442048f3927223ca482c963120923f64b188fc9157258c455486992c621a247dc97911f5230e4bc88c2915325e445448d99306236241fc983107d24064c1890091b7263c46d4153931e054a464c98f1191235e4ae88d6926725744cb491792ba25d2487c973121d21664be8858906f25ec41b469192961a4248ac9490d21183e49b860e91b724cc30748d9926a183a2a8c9170aa1235e48a855087af236c1eb48d591ae0f5a437c8d907ad20fe46a83d682a721bc0a94009907e002241ec83d001120de41b8008908321040044845908a00229a5c6a50eb54a76031929ca69301b4960527780d249da94cc4a925310a261188288a44308bc91051dd846247728f9c80b23e547a603491e8a35f0a6c8d7516f889645ba8b6c44b22d9463e225918ea30b01d48c2416183c205823dac80b0f690b5e11982d69047202441148279012209a142c23105090a0e118828283fb07740fe425d845e097212dc22f04b5095e117825684b308bc12c428184620a02238c44b08e111de2258476902f201c40b4495889a125219bc235066d157e228855e84ab08bc12a421383be084a239c44b08e511be225846ea2ab01e48aa52ff8cea4bfa97dc6f925f5463603c918ca34710d48d140fd901203f289cc07d227145ae225916aa68f018c0348f8ea68b0fac1f283a8a687009c3508284a683154c2e7459383ea164c414533f90b62382991c4b326454c86155894684db1b74116932104d94cf630a8528a677011426480a0a67302a408653378f021e82928c03b24a14cd60f881832667007407953318db24c8492443af899a11342e083aea65f1cbc3ac52e7808a1362953c20b035523ae36592a6913b08b436d8445244a25344bd889d11d64b9c136510f8862443a441c88307ae250c46d4287855601bc11891dd0dee0c341898286a6570554995532d80de0aac94148a791ba229a95cc29525714cae1d281b0850f0a1c994c38907ed4c9e39790f6a38b1b6c8e253258de61cbc3585323807646b48919250a6434754386515584620e948aa525ba4b61c2a98fc6230bb107de0fb80faa63b08c41cb86fb05054c6e33b931989ce148a941c2312505246e4c1891aa4a3110c35b9250a61711149855317a36218b40ae855ea43f164490f49578db2255a22ec44308b94c56116826ca57308b436e92b8a627104c1fb526d845a4a7417f926ca3fb04cc046518380f208c41d291fc92ef1b6c23f495792ae25dc8c1468b8d161c2a988c1f10305251e1188946a61f0494013530d8c8a1a1a985c5a70901251e1ca8946a4e749cc48d53098db64972944c7a90d9e4a22983c6b524494a0e37d9282a60b1cc4316530385de0fda906c857241a1c2a980d20d10ad4bfe3c79190a46701ec919457b8af618b297ec51d0c594bee226807b0b9a125223ac04f08ea11cc2c8852b89ce18b2293c5270c3a14aa97cc6bb0ad21f0297bc10d10b725ec42d495992e6256297ac4e70b764a7c31652f385fe32ea978c5890bf149c6362927092db229c3e088dd12d94bbe10481aca5db052404e52eb8cea4452974c11f014549c62c5927091a7263c46983d6a5cf065c24052e58cd61a1a971c7a90fe94b86360872f0f3e1d7296fc68908fd4b761ba9276a5b70adc05152d98082027296bc231128d4a4e3f29293114d4b562c685fc8b43010404d459d8b3a184c2d052cb81524b2a969c68d0fc94ad603492b4a5a3102417b52cf889611d2965d2cb24d14b3623f92cb821a4b2642f88eea58f1bb439152c58c4618742e7528787d60c5a471c8e312fa01a494352c385164b0601f814b01354afe1ee8316a57b00fc95dc14b01394ae61ba826ca56f188c2e752a78896012c953435986be16343eb434f86b20d3c1fb52b5a4d2498c8f6c22d23d94ace0f880f4a5631ec43fb52af8d8a1c8a956c5a30ff148ce377844d099648ca955c6a10d46009a923c44506fa491c93b9263a4c623ca954c44d0d82012c26392a78a2211ca952c50f0a1218b2951c209035d4a86337862ca53f1a0c2fd5187889a1bb42659186a53b1b8423f529b83e2011c07a51c5a38a229a94cc05d24d14a5e3d683f6873b0e741d183f6a52b1a248e8529391ba25da473c231050d210e42188e692df25ec4b752918dde131c947c6c50e4d4a3640d8b60a517013c90452898b2a0d7c3eb528791da47a28f6c6e723d94a16397875ca5070e5c1435281888600c422e5271889649c293fd2590eb1172e2e5862ca4fb21ac444527b85a60fda8ebd1d711c549e611686e706fa09b2938c04f24e149de11686e904d94636378918ca4eb1b948e852739306) (ReplayFast.packedGroup 6 0x1c96214868b88820f6c1d341099f2240e488480632096111410590430d1648d40518131268e08b437491e911da23bc47a890f114e40040a58f1f0326063c293826f0dd604247a38839006e411c36293670e4a13c43c98546a6bf1aec22e5109a2121a2a91bc67f0a8948d614582b72212400481c9361208944269a390488d171a2c7c850098b164b3a345d0430416412c34590090146052c80080a30262412481c844500be08b49af91e91e3e23b447a91bd0326063c0ca88a7129a09bc084904f1e8e20e49ac80290066411c7dd910920a61ad4805c79b0e0d402634590430416412c800805f0516413c82490390db625f449091e9129241441b991bd20aa2534379916520a63ffe35a879b0e1532fe8f491bd129a2cd63cd870e8d17082c82580710d1602840148045007e0104800805f209e40e48238f471f7608b422180a908ea054465f4b2fa09a06ec7dd4afb8f36413a4acd04d0b524152345c071092a1b549a990430416412c145868b12b204c495e923492b301c404e803f262e2cd40cb8195165e2bec3b5c6770866084a345d0091ffe402c03082ff0f2e09ac450910712b22534345876aa087410c91b80a3044a17ea41ec83d02194d9e02293658d8a11ca937c7810a4d48de93782b7208a412c91b926f2086412424c820b2002411c93881b91f7549be91b926f20954d7e36e86e920c94a7e1958368a46f412c821807123164d4c24a8693246e011423984e7253e14a2821d04b20864d7a9b1c6ed0e4d410e038918b20854d861ba8920815f02bc07a535fa09a1284824535d8dda4b8a9adc33102c149469289044907b217c41e5359806e1b6c23a926709014d5e3118512a4c300dc23a86db24c11c4648788e48e1f1c44344870ea2131654884534780e2462a8ecc33502c140f633c82129f3313ac05b4f4da62a0d8e42088a48417412c036820b001e00a4022803f06c63d340d681ff1f32028c09891d91f223d160318f1f1e8a4554378828505f2044442e885f225e23bc23f86890dca41847aa8f5189f2116a7a2c0631e8a40f47a880a902164cd642e885f225e23bc96fd2df08b547660368363231641227ccc363055e082c049828b00da003c0d88373035a3d348c5803f008a412c82489211f1e4c5c7a88b330cee48a27a6c06d06c6462c10580452096412424c904686c70d8c7c84cbf906e23821b1c363014604c4036820b001e06b40ff8cbf2096011401f92370052149c7a686f7050a0be48248063209e044436d885f11de11fa7a6d04900c63c7c7a2903d208202a423a933f02153c7e0318f9923d132fe825820b001e011401f923700da46749a981ad036210cc33b8529063e139c7c8903920a2411c7a382ff09f232fa1b1cf911e3e412c036820b008a00fc145800f035a07fc0d8837306c6024c7a691d9262f04d47a351d9851601b41b9836300c6413c36d847f1f3323bc42f810b1f2f02a47a34f519e8a13e481e4f4d9e9a04d459d4f1fa09601b41058045007e0a2c00781ad03fe06c41b98363012600a424a919d26a61b547a88f971e3e3e647c9879708ea3d4e89193549ea301b4145837306c6476409a8f511e8a3d4c7a58061262a1e5c8ea9354a3b301b4145837316760d8e99a91d9026a02a498b836320ca12bc82d5317892a467436a931700c24c54450885f021547667a884af1e95082e03680a123b2082c15b9044a3b3082c036809d0142052c8ec9357268e0aac82253478516412481c934712423eec1b99174a68f4d1c2228f9120723d1c11691e9124202a401988f506e621140a781b0a6af0a2c0988495233a4d4c36a92359f2240e48288f4700c248d28ecd04b23b249ba922c155248a009c97ac4ef0a514766825806d092a410c3498e371c6a48dc8ec92cf0b064bd423953558d6e1c2a9a9c6f5092949be9379048a66b3e5c2578f92a62f4104257903ca46f413c2579046a353474c2a45043a09a12e48274921a3d2498c93b447589f246d21b1c4a30932417a105c06d014201b48d49237055e027410593170262462c29386eb25ba45ec145904b209217ec9a3867b0d0608742929229035e06b422784ed06e6008c2fc89210f261c6c2a484730d62242c2cf9107237a1ea493b847f0dca410a105d18b25ba45ec99a8155242a49140ef820b042a149441487db089e18a427780270d36446423a83630b2d494e92991e8a46f01b4825828b235202740989237257a4124827879b0db61c3c4a68951237a243c23f854700c613c478f84f91f264d463658472a69f00cc41c534d874a460c3c787f89f83071c7e05335a09a4cae0e38fbaa46f0ecc036919d057546a603691a9013a48dc98bd215043a17ea91bc06d246e462c96e85270dd6412c8d49049093217ec341922912421c6c2399046a5bb186c3118524a46f412c91b926f8946413a91bc06d07660aec8ce9048a3530ecc036904b2352462c29392370dd61b14936c79f0e4146a615d919d2351035606a8026a46b02a417f810d246a09aa8d4d1a920c6128c833525391ea229c1355251a09e491e14a9038a4731bdc1425237a46e418c24c905ca46f12b4250905aa2f718448bd49218e4217e42fd89210d8619142cf51c18cd648a28d4c4b9094241928cec6fd0929462e3778494a2f71854292516780d249ba8abd115262d11d62258474a1fb01cc91c49978dba))) (q (ReplayFast.packedGroup 6 0x3f0637886c71f7f239c142825b221e09627cbc6d304b53d5636982589ea719bc8a44f4b8086026a7a4c06b01393d161ca913912424b5a79bc6dd052e09aa793c3151bb31bdc8a84967862a48e2490c271025a06ba2c3cf5308e915ee2ae87b102c10a1e2c3857a84170ce40c341118d6e2cbc23a410d80ce4c2a084cf91124201bc8258111055e4b0498b892102220abc03792c10de20a1417c810909aa133c26b849720963f04031820b1f7e259c0868f4f015213e401b9042821b01bc15786f1050a0be49608967021a3cdc6ec8ddb03823d2421f8286821b018c0548037021a401442f85a711de11f24b3c0631f2e259c964847c84173f04031904b12420444157806f25821bc414282f90212135426b8497231a45541058f4f20d202a437292cc8417018c7a5820b242a07fc0878f4510be00dc47792691ea9082e1058f49038e3c9a105c063015200dc086820b10be159447792691f893d2e0318f4b259641827e0c1110212133c8244fbf8212044426785269f2f41742d39002966b0bbc3999066841702a427c93348223412c0848497124201bc088820b09a62cd48274f838852110278fc03709f2151c486890b225e46f496f4b3580c6411c93092c324bd082e0888063209611e4490806f0212125c26c8045041604c482786db08fe46f44a6809b05162cd2105d04f022211e408484d900c6248403784970db611fc477885f209a3c7c37b820b0132052c14282f91f2e0432105c9212096042424b804500de082c04d4f1f88f2149a71dc79720a138e619583668e571bec142411182120444266904882234124084904b12420444155806f25824c5c37e8947050a0be471c892100de0aac08484c920964b0424b872a9c733e0c78f8f4f200e02a423a805f25ee2382395d3170e56413a65fc33323e50446824904d0212132408881310296413c08484970e56412a4b3d0031e96017c99c472ba08e3d1c23a84f911ca243c91b411182221caa42dc2d30d611cae490806f0b424cac82245938c36188c29441118212026404b892100de132424b904d0222402a28dc4e709de4aca105c28b04150446145844d0462412c0889317209e411c71b8e350d6e1cac28a851b269a415436c9323235a3eec4a781550b2607c4935896720a6060c2b087a506721f02395d24520a23eec36b932282230a2c37e844d2096044428a851b041638ec71c905920be3f042c9906b0ac62d445a485e3261a2d4a2c9c5930e56455a088c231248a4df48258fbf22a206c40d782f9086e0c7400e81ff041a0b2c29484e701ee411c65f88e110b6043e0888005021d3efe14583a51f7e415c36b86d920d9415e9918fba9f7f415c0e38fbea6fb3f0482c537ba3a611fa9bcc6210c56149294ed26725394dd62ca8476a4bf1b6c35b925ea6df1a743ac534f8cee084a8b2c73720cf02b416b50638816101c3ed4f1f9e3e419426b90629e3f13342679066969f11d427c9370965f448c38349219f2240e40848b2f09aa135c24b9375209647a4476912f12424d3c826904720022d3c09893170376070401f92c11f76411400a801703e24acc0c1818509e20d7c2b090530d76115a5a7d3752096042424b8921269e400459784d7209a169c26a904708f23c7c0a58b4e9e3f47a4476822d00c6111478f8f47015200dc0c78838a01740040e09044965f042424b9375209647a48de894d0dd22484827934f200245940989317007e4b0400a900b08f2176c26c85db0a224acc59751658212125c9ba904b23d2413c8de894d0dd24594805d04d09a6402c82351658212125c9ba904b08f224849a790010bb6136402285a7092e47a447889310d9619fc9b785ed09e245929a7d1e911da08b4031844500da4d2498b8f1f1e8e07fc0549215035a3eec0a7934ea6eb4dd481c53778bc636429bad04b021224848248497099e01c426492c1209e411c7a386dd209e11d4897894f20154dce37586c10f3e1c8a9b8c7110a8d3e0e9b884cd1f054dc683184c920b94dbe8f491d30a894db63238686a6d310d41fb53618cf6089a805c6b720154cc6036809a969f176c8bd867f25ca2d3a95cd17b25c945962b08476a0b71b2c23b4f95871606c27c9c065257132fe46f8cbe9f1f0d7c2cb4f7f91b621ea65fc4751e4d248608484970516024465f84d7099e0adc81c9049209a41149b0892120020dcc0d88155265532fe8278109209632fc7bf4f8389a6416a65fc28b092e32fc1458497099a13247c8903900be1b7482690470d6e46b4998826d12a641541b989310df2459482985630cfe065c2f64f7f8212412c15d828b092e3dfc65fd039197e41227bfc091012e0a2c24b84cd09924da47c18f8f1f2a3e4c36e86b726463dfc0aa917506e60efc13681890ac2001a9b4c28b2072413482386dd00c21adc991826d06e640048ba8fbaa4b71e6c825510988fe1e5c92d420b8f3619fc884854882133e44084820b055e1bc499fc6c10e4d4cd6086933f08b1401680290031e6e018c05484f920874cd4086420b821201bc8ce90430416412c800805f26d20284022803f20924986827904724c23d1a9b4d04b0416410c084900100be01bc8ce828b0556412482281c126d14dae0bc8160a6d3413c82686db257a11fc7a388ed237a44bc4a68475208e493482992358d6a1c3223ac03708e9442648789510e1d) (q (ReplayFast.packedGroup 6 0x397c8dd84f909322c9c61d5479a92e51e2616d48b1cae00a46f083f107be30b4020804d1b6e0bdc71a949b1cd6397c09c84b125963d4472d88e92466215c70e80590119528624b84cb1cb64b2c72f549b8d8218ac30c879f29271cbca47c5130eb930b6a458e5700521b046f081dd1c0e523c3cf872f293e125c26584d71cb6397c8dd8db700a6017409c84f90eba0234127824710a230b45ba912f02e61162a47ce072916395c6f08e6b2926010c6db8e5f09624b2ca478e5aa927522c02984d71cae1b046f08e5f237613e43938b279c6a381c1f883df07ce0fb40f181df01260abc15b83191ca60d9c097833d1bee04d4593548b80521b046f083df07ce0144022804f1c6a36dc703949329161344a4d8e5f0272527471e8727055a1102a4fc6c124d95276a478e5b0dd212948e8549b9c0e36dc0ef86d50de21bbc71e8e5b00b606dc70e94950b4648c41b99277293322944798482a92f078c0ef8131026604bc6fb549583c2077c0d6549385160a641478e531c7a46343788e1d292206ec731549189a21c9aa47d233291b06dc70e548b809e381c0228db7038a398aa44c1c31ca5521e2588e5e970338d40ee8b8100520104703816b03ba090c44c916908be05b45c054858d861c829b8d37108b5520e25e851f1d21475e8eb808ca9030e54918547f8de20a12905c497241551f604c947b8e3e13728f0d1e1011951e624f91d0a8ef065410149378c9e104c49b4fbf8dfa01f47df547586ba095aa39c0cf03d951c639d87470d6151be36586c90b2d49be242812d24dd51b640687350c5951ae31b93cea8d3067c0d28026a8cf197c40081d70c6e2362a32c5d50bb2154c2fe54638aa617c42cc546186ca13caa2fc2d1063951763a287390d61516e3e287cb0d6151660438142a8af1a7c34987d6928b18dca2a486d90da2512174c0ed03f90b8e17483cb05c54c7e337931f0a59515620080c703d9514e86a8f13093e438a779c49909623bcaa28c2710635513e08d84910a4d261631d87bd10262614a24544d8b7a1492a25c419102d51262a785e10add48f691e8366a88f01dc2ec44f38da2097218fc60909e615b218dc31f07ca0c6aa22c11f0f020c72a21c077092951063bf943ca68b09c49a28318a87f19b4a1ec43922b150ee2158318a8731bec14154378ab60582a1ac6130ba550ce03a8280a8634b5c293542fa5f646741d4542d8ce2466aa15c4ef016d4e5e36493970eb916fe34f85bea8530b149ca542784e609ec1e254258f5e157aa11c39500f2452a9d1c7b12745508646988ad05c1507ea0b8304a83b19d48cd541b8d9a095aa0cc8010ffe3582a0bc88f117950561308300a82708e417083d5068d5036138831883df22d487f81ee920f50341a5460d869222fc46388d3120e18342b75411858a0b92a07c63f1025503646188b0a81722bc460940a8927124c293540b85ca0f541a452858d924a12a04c4ef022e02daa03c749280b1cf435854018e5e1b243ac40e381c65002a01c2cb023e1e3c21c831ca803035c01353ff848a0ae29fec4f30ad54fee28993f98d964b3a9fbc649102d4fd6466888aa7e71b3c23953f18dee0a0a9f7c07506394fb61479076a7d7221449153e985ee4f9e366825aa7cb09141b453e38aa617429f0c82f1aa14f7e24786b0a7bb09841c053b58d2e4ed29edc8bb119d4f6608f91faa7af01ec8a5486f864a098443788bb06054f5637987f4a7a746c43eb53d18fc236429e7c16b03d5447e88f8348a79b181c28053cb88560c729e4c5790c594f1e19288d2a78b0cec17353bda77a13f29e1c3fb0c72033c0b981eea7831bc414153bfa776072a9dec90511014eee4358874a7730bdc1678758a76f1b243e993b58d4a1d629d9d12706954ec60268254a75f2f940678b6ca75b09c418b51a78196041c10391a7275721a444653a98d8e4e9e0218258a68f133c9a3510580e644129d2c6e904d54c4e3eb87d106564c4a9d1c157066d4e4e9c9825ca7434e0c1fb4f2780ea3c9a9cfc6dd00b63cdc98a8325083a4e76182939b917621ba471c53911c54d7e2b4935e92cf01d44b353998dba46b29cbc6a50fad4e5646988ad05c94e4e078818691c7238c22d537d8da64df296fc04d25bd4e461fb938f8f5a0cda9c6c675104d3efe36980511f7d4e2e03c839511cd4e2602686d106ca096a804c4c520114e1e369805108ed4e1616b83f6a7071cdc16b5381886a209a8fec02b00ae47f24a3c2a5128d4dfe2e184c523394df602892cea41b00ac36b81390f2e483404645bd8b7a16dc3165057808e07c493587db0ac20ce482b845ca69b0bfc79b51098dae442299ac6bf08b608fc27882d924014cae9058892a61b102c0fe4fc185523f02922c6c524894bf628b92fca61707c40a3921ca5bf0acc363876f86b6096a3b6c33f25bd1a3e3b6868f0edd4bde35f845aa5671b8c015813325654b7e35e8240a59b127c23f4f518d7e3d42965c6e1005604e48e852c986560eaa961c6e300b604dc959c2ff011a478413552678dde49862658726a48b131c23952378dfa0a12887c4f108fe499c22d506d88b6448c385506b8c22174a834c0430141418603780a0a0bf1b1c12c505d8aa64a82821c03d0d7e410c19e905791d2211c12050438aca1172803c1f1044d401601f809ca007169c25084809f8b1afc11f912908b9) (ReplayFast.packedGroup 6 0x144c27c8a6e83ab011402180411cae38d4703829b208502fe0ee822f139e0a4471a409380b208a473381e103be02fc0d681ab06e60e541cc8e3d1ce6075447288df0ffa09b441b805b129e36dc897809283ab189c2ed86210b9e113473986dd0b4607840f181df128e009c1178e350d720a44136895700b601844538db71bee09a417c8149025d02fe02c81e103c638740ea820b089602fc01382311c79082e2ed820b113b07840ee86190c4e06147c78182817f387403282291cce1b7402c81d5128e37841f881e107be078c2259173004e0bdc71a80350d720a4405f81bf1b6e132444e8e5a817f019411681dd03be266c4eb8a1f13e602fc0c781931e99251e25c8e5e83ab075402c48e5897e12cc6db80451cad237e14882971c6a010c6db41d59c3a0754020820b8376381a0eace1d037e36da049c0450082395c46f8e0680b308a47338de103be075402c80931cb61b6c1058db7008a010c72b8e35093a0a6c1488e531c7a397c9968475290239cc4708e1d237a019c2d5848084170a7414f82971c6a394c71e804d1c0e077ca40948c812701640ea82291cce024c6db829d041638d40268e0681270164145809303aa398c1148e670c560fc41ef862107ce18640228043099a0bdc71a82911c7a1bf4051828525d25114a49852884170a7414f82971c6a394c71e8947291901661148e6703aa01641058db7097a397a105c0451cae12bc72f41b583c2077c2e181ac80b308a473381d50ffa00a46f0862b03ba186402c80450086010472b8e351c0e397c289847509f223a4423824102d62dd404b8ba480b308a473381d50ffa024c0148e631bc236dc02c88e5036a082c72948e592ca02323fec6b70d72395c0288e348417214444a912f005223947398a930ffa395c105804d1c0e4d7c73787a906ba1f5a105c02903ba38d410580528ffb00a4028804f1c6a381c120833906861ff47374a93912a44bc014856108ba395c0288e3529160902472c85512aa20de36c870c8edb093c17b41b590a2225489781b51cae11d472f41b580a2013c71a91af1c0d01660f081df00ba016c02c8e5b1c7a38749bf85c3036a0e9472b8e5f1ce613e436c91248127075401482291cce37841f883df03be1acc34986cb0d9a1b2472b82f71c6a39bc41b80931b6e014c25b88e50ac211744748857108e1db47298965011a016c02c947892cb04e472f48e59cce36dc25b8e3503ba239444c820b84160902472d1691a89024e7378e351cae0f7c0ee861907da189c0208e070b3e0dbc2b48343185e2e5463a8093018e2ca241bce350456395c2218e6f00520f7c0ee861907da189c0ef828b05360a741488e531b6e38f4020932d2716381c2cf836f1ce638742b483430f4a05445ca8c7517e24be405f8191106e25920eac1d51cc50b76145829f053a394c3b78e3485b707840f186ab242d07561148e671b5637841f881e103aa0f7c0f18e5f11ca009c11782310d361aa417b8e351c7a00d435c86dd05222a4c59392ab0e16253c4a68955112a441c42a823f04820b7416d948b27f2471c2628db71cb64b2c8fe939ea917162c2c48e07068639ba955c22f1c6a1a6c1ef83ed092e4b3c2c585891c0e0dbc737834314a12c9e1148e670f36397a549ce5f1bc218ac30c8e570a2612bc2c387930eb9239672f82291cce378431586190896113472b85131cb612bc27c8a6f09ba1e6c23a912f129e239448786db09f212bc9aa828b013604c42a342298c56078430c81e3164e08a4013844b1cbe144c6f0844b1cae13e454649a5839236da4ccc75b290a205a114d2ab1cc60f7c1f8822f05ee1aa459386c11bc218ac31083e70c32397c1148e570a2613e43ae879f1cd64564549881b1ce6461c2914229845e38d401a8b8107be07741f6927109a2381c96785891cde0dbc35e834313aa287406380bf292226944cc81dd13aa08c471e822f1c6a08a4145949d048236dc44c81491bee05940308840a557397c2ed86210c321a1c33f8ab49a8b3d4472f410d846238f403486e9045e38d40f081df220e46f408692690902387473985a3036a0e641b98e53051a49da5c0c1e103c64aaa593d48b1cae2c9c6f08e5f237613e472f8e630c421864343867f1add2c9e5c08db7164e0a2ca458e571bc2397c09c84b11a8a132c72d805d1a97352c9b98e6a9a971e6478f4d45964e0a2c3608c2d0e4d33be40d8d4a985b18ac31086eb0dde148a5c0d48b164e0a2c6168e6309ae395c0218e350d7e010470383df07e20bdc3608de103ba397c8dd84f9170208e49338e5b09322e940b686c10c32189c6a28cef0b3e1f3491f8c438d3a1d82616ce57008638d435f80411c0e0f7c1f882f71bc2077430c86270bb615942cc8e5f237613e42568b81175e3514063809516792c9ea4586c10c560fc41ef8619164e1e7c3978c2d1b6e010c17b948e985b2c9c360872f0f3e30b4a4580811cc6395c6f086190c4e397c8dd84f9292e1d7470380530b32091c2b28c42964f30b4731948b1cae37845938db71cbe30eca4bc139096a00a40ef804d1c6a3d444748857011a07240df805b1ca651e670e94231c7930ee0e28e06964f522c72b8c2d1cc6010470385650c4e18642cc80431bc2397c8dd84f9164e310a616d48b1cae00a46f083f107ce30b436a86eb0de21bbc18c8e5b28f236dc021804109ae)))) (q (q (ReplayFast.packedGroup 6 0x22760df8e1c8ffb398c72b822f1c6a1afc02c87fd1ca6410c82b8e068ffb398c44e8c3a8dbf38f41f383ed230e48cc2658e73076238741be8a5a81a7002c02c804b1cae521c0058059008e381c0248e35017e034c36f948881a7034c72d800b00b200a405f82dd1c7a397c3fe8e6b258623a46fb47fd8dde002c02c83f107ce1ff428f831681a7002c02c80471c0e012471a80bf05ba01740e18e530dbe38f406986eb0ffa0be449c46df855a4a0c36f49a18c420f9c8ac49398dd2494a474c14713ad1ff600880130d820f7c30c872f0f3e1e446bd875901de1d6a396c16f02da2b92114c16b03cd02fe040872d017e125c4758229017e1cb424b88eb1d0a12c474d40bf9cce397c39680bf11d224e40258dad0092011c16e8e351cae1ff470389a11bee015c0468851225e2254721845c9343051c16e81dd134136b616e81dd026204dc72b8df71343147c73586d70f2e4d544a7912f112a37746d680f8927323a405f844d0e5a0b746fe89391c9626847198df5011938ce0f081e300aa016c013822f1c65268639688e91272392c05f844d1bfa020416e8237057a37d404680571341392e0ee81e3026203cc6d691291bb926864d0808c9beb21448978ddc934307840f1805500b6009c6fa8147134124e605f844d1bfa23a439682dd03ba078c07d91f505b204c4725893911322154046805b00ae051c6fa4e4b83c6077407d82f51c6923a6472872c817f1cb405f872f11d1391e92e92349c8705bc12048e985ba07740f18e5b00ba1b6c47488e5011a214442a912f112a25546d68ddd01f61ff43858793235d377627885111cbe46d472b4dad85ba0b6417a89391c6923960ee81e311c923a602e81dd03c604c44748029006203d42888e5691d304c416e81dd03c636b407a80f309e2144472f82d905ea395c8da8e3511d2211c49c4dad82621b6c16e81dd009238d46d6804b1cae1ff436d910e9b5b03e416c932b1271239601488e492af396c118807523a207840f180290062009c2258e5691cb00c40178e571c6a144417a80fa8e5b0b7402c872d11ca01d46d689571d1637747218e4b2596391a745c72d12ae399c74886dd12ca0b748e88e5a9b5b399c16e872d11ca36b44b28e8b0db64744748c02b1bc13a2e3968e5a9b5b36b474d84ab1d1535ee0c58c2d8c420f9c4134b958d6e116a4abc9570956129474d49579d2212f474548e58e5a4de2135c6e304d60bfc6fb472d80b201dc03e807b00320b7471e8df71cce378470e8e5f0dba00ac25e92c323fa39ac428884f10aa1cbc37a912f220e255423a92491cae39cc4a58fff1cdd0b76145848d0e5a2e5447287e300b201f4145848d0e5a23943f18059172a01d416e48e59cce0a7471a42dd8e5a18ac31082dd0a591cb68b98db685bb12341458b950dee1cb49c5848d05163874733829d1c6a1b343f1805900160b740db8e068e5b399c14f8e52891b255c47286ed185a0a2c360872d0fc60164005825b00aa259431083e70c4e4dcc96393630f26125c8ac83bd0ff212342e894911bc2396c72f8f1f1cad30b6145872d0fc64dcc02c807b0c561884039852c91cb30b4396828b0fc60164005905f0d82096c00d822f07da189c4ab835d0f6a501439147e380924ba2396d1731b6e45cc9cf8e3505160a6472993730dbe0fc41f3931d27de4a0a36fc3e70c424dcc8ac8e6b231a387411586f104621b041f686271ce635ec47286df1036396c2ec8e6f0f6a11142d587a50d7a1f8c556872d0d6135ee1f38621104e2394739918d1c3a1b0430c8627089a01f49338dfd00b2398c2e9804b008e397c93685a90cfe1a1c2cb8d7a91cb39cc8c68e1d0de21b04310862711ca48fc3cf8e6b017e132c73185d30b524dfa9cfce3d1c6a0a3c6db537f9036365297cc5a91a5d4ba636682f504b14aae0479124a4db381c2b28e56a46f051402c5217899e135c2e75173a2e6473e005803f00b1287e0f081e3143d46be1ef86190ebe1d743648816a2e73e3c145809b224b052c02c4f8f8c5618845934f4d8c56188402c8b2780d62c9a717c041030937f60f081e3046201f40134deb81fe14926e9c079072a0a026d7c667040d36b625294829b571be424a4d4583321f847174c7580fa48da5f8d0f915dd2e965d28bf1026604d46e14bf19b5a04dc6f54ba59b5e374c09c8dfc972b38f414b8e66964f01c42924b11894a4b2a584c6c10dd649b2583c4f711b52b860ee81df044d2a4e374848292cb01646f089651bee04d472f496580d625946db4a1f8d321a6c0134a0f889a148a002c4f9000926160b7898493e72b8458480cf160d275e1f883e703c6077c097851f0631034e23c80be800b126401b85471e3e2434002885901a5269608f814c93371bc4391495787be0f9c22049478dc24742472c2ad0e45237e360875d0d3a1c8235cc28b0e4509b6026946084d301748e79298845308a425b84bd1cfd08a66e184af1b75082e44a894f0e1107560678b10821b1a943b040bf8c56188429140938e5e478a02cc0590126394c4d282291cce01640498e531bc20fc41ef894703aa08bc11882f71c6a38f415d80350d720a6c36e80bf141e1c34505894f129a033c897810d08b6396c2648e5683ab08a473380590126394c4a381d50bb607840f180270896113426c844b1cae08a47338059128e378431586191cbe) (q (ReplayFast.packedGroup 6 0x148a9d2c31927260c7242dd11910b60fda9cfc04924394e6603a9282a72701d44735381865e0fda9bfc107040d4dd666c8107182d4d9e34b86930ff54d7e197836e941f113c507535980f225d29aacc4517022de29a6c08718b14ce604d84dca66b012c23b532b803a06c2992c7af0d614bde07f818d269d4bbe33a8822a5d301bc14051118596103c05f911105ed4b861ea8302a59b02c416b52cb869a0fda961c679087620aa959c17f03f94aae3c586b0a5531fa435852958cca081a93fc1071b5949d611b82baa4db10cc1fb525f83321994102525d8c865152929c0cb05c92376172850111ba22d2925c7730ef21ac2924c2450581491e3378528a46f032ca2c5221890a175290fc7750ef61ac28d3c423234d238e29f88e2a41b011c9c94f1f897a4832725c4991e3d180e3358e4a863f180c18f4269895209a2884c4a32211161e2578586a433128c9ac51ff893a497a731c4e71cc538ce32e8e32906f1ad441b47fd8d7a1ff28fec05d259926161ff8984a3d71994a3b51cf87fa4f3a8d7c2952731467620793e48a37011c28d500380ce400a7e2c07325dd3d4602d934c806b00d47a84f95807a3f120edc15b1f29054e0ed815291af112446b4551889215428b9c29b248d459e2008e90a25319ac8a451258cd64db26f0c4051bc1443e01e92f6a0bf01a49d250578da251d2804c03b26bd39ae027900893af19dc73549498d9a275a1aac355129123a636788e89bfb11346fe4f5580a23d52821c657289540f615a93a89fff13549b34f8f80fa46727a6c05124413cde217919b264a209a748c64128e53a2e8b588eb05ed05f60be81fc9d0b18ec0b6840503d539ce13892189cdf19b49c04b818c822e02735c437025a084a733d0a9037e404a731c6cb0a25397e13a877b2239396e3bf80fc9caf069c3b545b18b620812729c20727560502725c5290c2a1a1a721c665032a08124b0c42112c138ce2ee91129c3b10c49d64df78cf210ec4134df58efa03f26f0c64303d9377629c813e9b5b064c1004d7b8c82032409f886310ca440448093cd040d352e03a91fe96172c2c2944c3b809e487c9fc4b81819207b2585d20300ee148a572c4390efe209252dc43b2079275e02482f504b925f6283850d0c59255e3648092870f051c9254385870e0f3c1c2494982ae4e3a49cc05b1e6d23a602793748a574d1c33784cf0d8a175c9b3864d0aa614aa472c64d1143139c82e489d832a065c5ff48538d9249fa3fec34304810f7e8978b94836b01ec0da40bf817e36dc1ef87fd00d648da3fec3df224a01c49bc43dfa39e214c24b83df0ffa01621efc853092e473c1ef82dd0c42189c038809100da174444e89650ffb47d428887fc913b077c5798b0b032a38723fec8a10ff9214e8e78f8f013918ae35f885287bf0f7c3158071099a2392315c3df113a18ac310889511cb4af402c489d87be134c8e7889d25562392450c1dd03c62282472c1dd03c63d34450c2f501e522767a6849702961ff244ac06b0a49214e01e88e88ffb38d472b803d11291b7e034897c87bf02fc6db42db8e9e03d2135c2a90fc5034e00d91ea817f02fc16e826b1cb61b7c72f82db07be214c73580d300b21ff444e40d385b60f7c069826b1cb61b7c315862111d6395c44a81470a49225616e81dd03c603d407984f105b20bd471a86bf11d1214e1ef82db1cbe034c1358e5b0dbe017416e81dd03c61b8496591d108fe3784098813711da23ac0798df7225e225472b82f5266a38d23fec6ed293d0f7e01588e51bc10b6e72f80d304d6396c36f80bf05ba1ff42688e5700620b6c376889d17010b6e42980bf0ffa134472b803104d6396c36f862b0c42228416d85230032006c36082dd07be1864397879f0d62062c3d487590eb639bc27882d905ea1aec71a88e988b644a411f42db817e1ff4450885309a2395c01880d304d6396c36f805d05ba18ac31082db11d202344279107237a459c71e852505ba09ac72d86df11d224e473586e112ad24e60f181df062a051c09748e99cbe396c02e862b0c42077c09881371bee480c29182f9062a24e471e48a184d618ac310852305ba09ac72d805d0dbe1ff472f80bf09a2395c018889d114239cc372885323a2077c09881371bee0c5490148a19ce61b940f081df1c7a252470e94950b4612040d588f506e6229c93b489d9ce6227409b8df700ea01cc71e89491c39227693a8e7290a702fc3fe84d11cae00c472f826b1cb61b7c02e86c105ba18ac1f883df0c3201644b28de10a26006c00c808d294213e4428884f1cd644bc883872f0dd64b8422d86b11a960bdc35d82b3055239bc7298e3d0f5247b473947fd9cbe09ac72d86df00ba02fc360808105ba0f7c30c8e6309b6112c3fe805912ca378400c802b259602341348e6b10a639cc397879f0dd6243c0c5867f0eb213c42a247fd81a609ac72d86df00ba0b740ee81e311ca144407d91f505b20bd40988e35011a214444a9295047d1b7e2528e5e84d71ff424b86df00ee37dc22680d31bfa38f402d80bf05ba2c24735826b05fe228442f889d12ca4ce46f0489da552521c72b47fd8dbe01dc6fb844d01a637f471e805b017e0b743fe8e6309962c2473592b31bc223949618e5e8ffb1b7c03d889c8dbf11340698dfd017e0b740f081e300b2009c47292a91cae521c36f8e630ffa) (ReplayFast.packedGroup 6 0x52aa6bdc5391af51dd606481e88edb1dd4215876c9f3f10145c04a6194c2222a3b6c775085e1db27c6c40522153e2e24385268edb1dd421e8775085a0f941f1840f0262543c3b64dd18de20b023b6c77508521db489c825f05064fc4a1c943305024ba43788079085210b46e88cb7186a2fec08395389ba33744a5d8bd718ba064c7c6881b1f1537467cf9539020e4c7c60d8c0d010e37427cfcbeb2a8230a23b6c775085a0f941f1840f0262543ca478775085a10a420d83e31b3e54ac65b8bfb1a76041c333937f111222344358869292a542c61a841b07ca103c09880871ca604ec05c874925661d3c23b8d2109f23b847cf806b0ed952565cf84050e9e5252a95cc592a56098466c5545810e554aa47c775085a0f941f18131291e103ca87c245200d523e6cf8775085210b4a88950f291e20eca8b8261020e3e6aa47cd9f0eea10a4a87951101fe5284a8b4dd18fc2065c7664dcd8a9e16c250ac67128791dd650a8d9f2aba55141e1955703ba1dd435086fb0dee09fc62c813105960f0c3b6882523f608c40928087291e37446e6881b1b41523e093948f22211dd61e183bd11ce006c11882cb274a1dd4aad5557aaae557e0988226aaaf085c50a955d2a8a0f0c1de8131279e1bdca7853cf83be0b2c47393a50036555c39793cf23c5557650a911d0f0228546cf955ba276465aaacc49d1e0d555e0058015081e094417b875501e91db6207876caa070b2ca814a15aa8a2854aaac3c3077a0a04a1980792a1a34dc9ba8c1703263e12530c87703a12856aa283c3077a28545308c591a6e54b6043952caa9f14e4280552d99b24dd4130955300d63e6a530c3bd078634dc62c8cd91473021ca969552942b55141de8d372a8a29841de954f0262089c1e18a15010e28e416c83392aa9553688094e294c30f0c62c4a3983ba103c098824f2a99285620782d9067208d41f5832d069a0bdc06d80eb004e28e45308a15010e090aaa7c3bd0786553c62c8d3705b20ce4043955599b2090e09882612aa640e405192c10136125c7ab8029008a41c435f8243113245a401a9072aaa7098476b55519316204aaa7c1df081e04c4127834d2a9b026c62c80871b72552e17683f685b70b6c17b5549807e026aaa3d479269d55162078440aa873a9c79081391f41550604383b903263afaa9fcdb91caa0a7c734553d9d4e3a8c09a8ee4aa77021c3b38eeaaa733a9ca4f829f1f495366a6c953780da06aaa9ace551c7e0a4c6dc55338dda20aaa98c4852a5f19bc291552d80da5392a95c3b920dd54a67ce8f8503823e8aa6ec3eb05ed531e33794c69327264ca6e55278df601d4142552580d6548404d55238e4646fc3768824aa430034097551f8abe18b2a8ec7652839546e6f090fb0275545ea8b8cd6aa23544469a550faa1e315aa8cd3eb28912afe4168abeaa2f20b466e53bf880a4efc885435386a60fdaa8ac53f0281544e464887aaa2320b469d550f905a3172a86c281286601e49a7550b881e093c0bd8366aa131d948ac550780da06c2a82c03f05ed1db63b6809aaa0704b418b55018fba207aa55c10726fe1d9ca55888ca9ff01cc8d554fda7e250e441254fb80da4cc400781b0a9f30c7418b86f700de239a3b6d2c10ed91dd63a487750ef6487c9e7c80b279d401e1b39007222d53de7af8ee702663e8aa7ac01501e953ce24b870c9bb301bc6ec54f1825a47ea471c6bf007a238aa77d231266153b61659147886e451aa43c0eb05ed444e2f091128703223408388bb06010c1e18383d506020c0c07f881b290e084a183c37f0702063440d821301fe0c1aa75c193070553a60408089057a1c7c6a954e78bd23602959c65125655396035934ea9c7199c8d054e180f24c7aa6fd2dd0ba153760cb87e10709225e44b87c092eb19e421d8974a9b7336c60c927f1a715366196815506cd52fea5f8d38a9af0fac1b754d580d2120aa69c7f1105553463b3941ea28f1e048a354cf8cde3e3aa66c7dd0eca207aa65c78b2321532624384da89271e34013910d092535a629c8d68a98f4ea42e854c5890a136aa48c3f714b61cdca4854c3a22a062aa3bc0b903d925d64ba94772585333666682611a4d530621d867927e225d496154bf98b6098466d54bd97922e046b754bb9852041c5eb54b9890a149aa5bc6770f0204b48a454b5846a4f92a59c3e306cd52c640682cf07ed4dfe333937ea95f327492e8bcca95b0b1417054ab91760c1aa41d48319ad4f3607893cca9532dac0838b8ea94f10d433a915890fb21f444654a5909a22d2a51cc6f24ba2e3aa4bd49718fd51e60949478a61f108c103510d82564c3a093c1e1065a4432090c12702410ba60bd82e8a9430ee4130949f9f3a50cc8375295820e108c94a549d91662202a4dc0ff14b5525e92e8b9ea92b2e7c5c08d20a927480c0059200a923048c16b548f81d6009aa46c6750efa4562a45c5e11b01522645b887a82eb05d40bd8026a90f06341c252078822481aa41c107182951e6091802692eb460c4ba807514b551de793897500f2084aa3ac2c307ed51ce1f583dd07e2216aa30c3eb07ba0da2090c121004d512e695819517f5501619787b495630da41b5804d04b12abe5578ab10d614fbe31f864317654f961968026a79f103c8869119065e1ac29e6c65503f94eb63bf87a0a5531fbc95453a98c46))) (q (ReplayFast.packedGroup 6 0x4464a865529aa7a550c099c133026e3d72a86c65703ba205439780fca41f031c907549b831a526a174c65508220ba251cc71f0f4105ee51c821702f549d62d0954903f905ee0ed817b14720f0c21e83bd0822316464c8cd92aaa34dc043813104c254b4aa985a12a9207f47ab865524e928e6098817b044e076c1e183bd193210b40988cd9179234dc62c950d018e021c1308a391eae552476b5517ab1a21eaa74c5530b3e166c2f888eaa9b7156c3165207aad6481c60b54d9a20222dc1008301031a534612f83a6a97f222ca50c877039d4f7e294852709da4f7a974c3670da20daa93ac0cb1add49b62768760a29f0cac9364dcd83ea4dfa0bdd14f082207740bd88070cae410c6e6842f2232201c97592e89b9b453c10b8c1703b633646e6914f042e3264ab582c5240f041c6d09581282e4dfa6e6d14f0822085c66c817b20861f140ed874b1932110460b8429058a55ac08394db11122234457886911760c0412f81071b9a2ae455a8d6f28ba032c38a927505c53736a5080cb2afd05ee8a784112a5605ea558d10123d520ee33285e11b990e06083838082f705ec8a78217156220ec60c4ab183b6453c10b817b2ade545c162956b020e465c6d18d9b070353449bf417b9dba05ea0fac88f07ad05ee0bd914f042e305a0bdd575229e05ec208838108820f8c20d8429240e0da41b58237009a07c40fa8cd9058a041ca6d8889111a22bc45d82e105c60c1420180cb0eca35c43d091450e3e4fe21c0d14f0822085c0bd957503b2076c558832306563364162956b29b60e0444487ff080620fa558c3690d9a2ac2666c88b10ee072a4c3c995103d05ee76e914f042e305c8a78411042e33640ed9575058a55ac3db8131020e261c05c80cb25663334220842929b62224446898111760c0412f94bf0caa07f4136817b05760ae438f94d90bfa02740359528a97f358c6b8863b0806204a666d14f0822085c3db8cd92aea261c05c92b31f06041c162956b29b60e04444888d0806260445d8813060218ec6664987820e0b14ab589871b4652fc9bf8889111a22bc43488bb05c604ec180823704be53a24c3c40305ca22b44599101130e081cad1c5ff102556862f484550ad6182427d559f85760b040379150a9b74dfc93f8d3aa83f1d94a0f54bfaad630646d18c5b26fe041cacf43819832536ca5f8380ab3f021cacd54a19a42301462281072941567620f8cb6ab374eac09d5599888210b4113559786d20f8c2205595a93a0b92a55d4ab2abd564e3be919aab23109445b88c9060d563e03981aa82f305e41b5558d883a22dc4648677060d562e035809aab1319cc10955878772021c0e5558589ce455aac1d20300164872ac0cda11b3210943b38304aaff4d3409d557d8a7e050aabdc87f10ee07328a7d55f085a453aabcc6f90fed55de20e84251a7554262119101116e081c182865b2a114ba6974941caaeb076c64c55738df61fdaab8c82d178d55be64d8c9d105a325aab6c29b20ed55464429550aa2f545c66d556b8846109460d4edd885e523276ccc9b018e2f2a767ced91d9e0a6c76e5569818e559e44088b305c5559643d842522024dfaab1c881018e0b1445982deaac319e488a55338dd654caaadc6090add55162a785b18cca16c2974c78325d154e687d8142aa074eec0e953cf8c7a4f3aa7ad203001647da666cccd189953c6aa4803f29e94fb6a78904f27da3ba2a78d563052e0a7481c54e590ee074a9e7c16d03d54c7e0388526a00f01ac0378316902b201c6fb80fd0cf21bcca61476d881e0d94121c2f503f9076e20781db078604c422082450786103c1f183e5085a401a0edc76d263e076c215813115c24c0c098822708560ef4a7895030dee4f3a0edcc592ab64c7c1de876d100e103c09889370ea62b8488c9303044e076c4ba8df701fa19e437987412a96530c40a94e500263cdc197836f2a16090aa72c131044e0ef44ba948f0487539466c41db8eda4c7caad813115c24c0c3a99561077a076c9f891bf04854c0e403840f2605090e69b813115c21db440382d90672089c66c82612a9640e483b94e5053a523c0058242a9cb551469b41db82624c7caad840f15c21db41de880703b650cc140807929ca4c0e32b904306be0d4498181fca9cb04c49a7822683b704c498f955b081e2b843b689372ac20ef440382d906721d04aa581db05de539432b904306be07f2a72c131044e336404395392a16539400582431a7634d45cf8d270ece05b47eb5539aaa63bac69d87671a695396098948fa662539404d41db8eda201c207813115c244643a9875707ee0bdc19783512086205c66c86110c2a148c22686b103b654e4a4741db8262089c07a91f7002a084c24781daaa97103c1a6954aaac73b441488ed6aac31d343b6555d82da5122aadc43d263d555e23b938700960bda98fc40f263e55062158440aa77103c1279486aa73103c1279504a63f4c7c207952b885e110298fd31f18b1543e6c0816d1791542e2d08041002e0612a5dc3b91a6d4c7e207931f295710b4220548f9b4254ec6cc531f881e1104214876d0e9a34dc98f8261182e0ee4a47906ea63f337465b931f17d5525633a9159104e1e0c95452e98f12516a848c28327e24ba43788eeb21220a7c85b548f84be0a0ca1992e90de254e40838cd8a63f107c6cc8cd904c2) (q (ReplayFast.packedGroup 6 0x10acafc8441076634dc4eb812d064a06344c183219192234c1bf82c304be0c5a114c17b1a1a031c2008229081a194c40b87510e7e10ac40381df2232031c200817b110222cc17282c307ee1eb40ef88070cee275c096852d222a056c8cf95ad271e09f419055fd881a205aa69c43529a557e621495688703108c1c055f58dde1ac2748d411293a3a42aedc40d088155feabf8c98ab5f1ea4a2b87f6aaff55fc5e448d591862352abfccd9018e05ec68682c52a5955c60eb95711a6d55d6abb8cb708423372ab8c16b064a55be44181e6aad30f04220552d880205acaca81e6aa2301a41b1905ea99b109c333842b04e20f04a88888f132a11041ed83dd0752533418c55118782109c3338daf040a03fc0c68e739ce63872a6cc41f119244041bf820104be528607f83169ce70fac739497392e6557a9c1d4a110fd465e187938292e725cc6cf498390f608a24b9cc59130632648cb94d919b20b144b944f3808613caa6cc42d08820f6c1ee8e73041238724c1cc5929b2260c64c54af9192234c16189d7025a063418b825f06fd260e8cb8983227610b422083dd228e576a4c1d13b232e260c5e694af2ae1260e8cb8983295e0edca8854af885a52bc2204983a32e031c0bd81311305545e1db8d36a32f465ca6ccbc91932100c063925d110222cca088cd8a32f0f0464c913b02f634345e4919724ba21ec0eb84030ffe34dcabf832511a653061619146a95f0f748a354978d9a525aa55c33107ed52a602494a38d8e096aa4fc29d211d525e021825aa7bb49f46d7522b82d64efa76cc8b521fe08a2728c42329b10bf617e8e510262550c9a695af1eb539460bd8ce885fb0bf4214913699d30eec68642fd85fa2de4a558409184a031c61a817b186204c41db898382d63d6c4c18fca85fb52ac0bd840919d252ac204817b05fa2e5c5cf8b85076a08e4a0d904485fb52ac204956929560f641ee82fd081239440bd8131076a3b64a968edf02d657e47e550918c86473a76cc2392bf939460bd813118ee031cafa8f5b245655d4822800b007e55bc76f829d051e423c83786f127250bf6a55817b08120bf4674cd0f1a720ed476c42fda95610240bd82fd172e2e3c5cf8b85083a09841da82c5293e41bc72893dd298252a217ed4ab07b21024afa81d707f2557c67482fd196e31fca57949685fb528c20e8261293e41bc84894c105fa4f72674c17b19d232aca8b826129fa41ba0f5c3fd0c7a05cc0f54ed99a1e326c76c82391eb648ac822525f883e497ab00c6930fa557fe61883b71869569616584372b4957f6063956724b955a60bd8ce9173e31fca4b82392ad13e5e0288f96aa2f528c130817b172e31dc688951724b9528e0bd8cab18de2e3ca51832507fe08e40b595fb90fe230c1a255f98b42010400b8182a7eb0664332838327ea0812afbc17b1a19558e461888aa95f08e4ab153dd87fe1ffc19288d507ae21bc46690ff27ba206ca5755f582f657ce1dc83bb19d157c60649550abdf449c1a455ed86aa0fdaaf1c98921fe473aaeec00f002e026aaedc17b1a2220b468555518c861014aa88de0ab8f007c00880f4ab1b34dcac3cda10fc23632a9ed4e32a1f49f48b352ab8d96137a907c785255514b60968677222a56b4af1875d0e6214a20edc7310a5905eeac38413100e05ec098842b2b1a0ef41e18ae12232076c10b913b241d50c6772879b1dd1483eac384130cae410c1af81fd0f9602e43e2817b1a6e305c55c934d2afe064cae395ad01fe50c20edc1db2b1a0f0cac38937082604c4a8788170ca603e4907934d2bb9543e0ed958d2b0e24dc1af95db2b1a0f0cac3893703b60d7c098953d269a543c75655dbaa86576aaf5c00b030957a641495b8abcf0dac0268368abcb005400580f6abc7275c33b84e70a5a18b42e39156abc3008400980f2abbf199c21382049b5f109c6d755dd9d46542caedd50f1e51576609695c8abaf1c4c24384dca9cf539c6a855d5a46246e2ae9c7812291574629c80cb0285569e05c95a6ab9f465c6cf54df890a19bca6f5587ab1a0ef4ac355cd825a572aac3c17b2276561a606c19703263032ad3c16303f9561e6cf958d07864d340bd958d087e0f0cad3821703b6561c64c55cb8f020c6aae4c7812861571e09d95b7a7560802ac3cc591b4234dc60b94e303262234445886910ee561c0b195b7027603fca188781232d50c6a18831aab8b1a9434e87faab6321dc44555a78262563421e83c302f6089cad395b092e72f24aa1925d293a25caad8cd9f2b1a10fc1e1843d02622b84ad855c38be2154c89fc461227d56c60ed8c990262550c9a695b107ee0b0c2018bc92b2a4972ad8d5b11b710db6364875a84a7094c1b655c1846608c418c545fa21a517aadfc4ed20b956f6338882aab774fd41bf55b986ce4ba412c55b78172032c0fe86551add56d63338e52ab671f8440f527b901a49eaad8d53d1bc956bea9e8edeab5b1e1c3c686b0ab57154c2f885978c9a11842cb55a98d3a1d6a0cec1a3033a009aad3c3eb2b4b04b44eb956f00f20c5aac6c17b2b03101caa0545f8636517c13d8026aaff36842108d36a703202c9c0556faade0c72abad21d01e60054168945f2adf0c5caaac6f711cd45c63269170a41f483c5c280c919114e0e0589382aa8732640638bc8aa7b552401f801501e554b60438c24aa1b) (ReplayFast.packedGroup 6 0x30d205dc0bb1b31349e0fe938905ed21361488f128703108469340bb81760e040bd8409109a0774ae788070eae35bc29c8ed9059610ac22083f7042e305c9a683c5084e199c1c494a11ca53b6605d87571ade14e41c08cd9084a085c9a68c1726ea56d264bc1071ca5213605d95cf0eae0e045e48d6f07fa032429c8b81110221a49a681428e0710949bf434782d655fa150c67324a9030e62b8239192d02ee0bd8ed91a1a573c1c090430f6e195c403840b18b207746cc8c9907f608e4903842b017634dc19283b5068e231445982e305c202e416195ed03f902ee1b982f904720fec55b8ab3081605ec674934d109a085c05c80c30176305c0fe84270cce058c1a58ccd118a06440c788ab10820a8415188a50e0609ba903cc9919b2085c1629206aa8710843338193199b3334102484d85c622c445a88a9109a0a8c3cd94589db305ec68681131792550c64c823907fa3b641715615858a21ba1c0c28b07010b1e16380bb05c952be21b94aeac270df4102561183ba2392b07c1a713ad5836248807eac131af411f52018096480288fd11f079557462ac862cab4f15642e755a38ca241728e1c6f92385561e2998142aae305bca2454eb9116233466b54bd883e109c69d539d858a0fec41f4cd7864a0edca7543cb87fe204a1c1c6930d9a567a1c0d5cf273a044c82187b70832195c403880f02f60e0c3ab87412bf20e0436481dd08560b2c88c94bd07ee1eb435882752b5a44721c0c17b1a1a3684a8b8d37064a55d46cc8cd9182e35bc083838126fe0f2c444888d118221a41a495a71bb90e0e82184190cae201cad18cd7085611041d98da102f634340bd81312ae2326440086c90f6e077460b81d9084e0e0c3eb87ad07ee0b0c69b832507f64e5446980b9117e07f40b18348aae31b240ee875d0e5e0b4c93d831d06aa4e3c0fe800f24010e0e69b8325084e064ca71888b119a0e0c472958699af568c6d0957119ad568e20c95f8aae3336460b8381058a3262a41c3b70691335e0bd8d0b1a6a0c94400817b192e335ca418d0b182a0fec162956b1b5e07640fa539d842e044a45ec2c508061ffc0ec939d060a22e445e88af1302223ca5682070676568aa68c2472c112aee88c8417157552f655e95d12937105c1fb53c785ee1cbc9aac6cd0eb13f1e1fe949b03d53cde93e92949777007c00c812e8f771d043a992a88d230f5419194d106010b26274862c82270b2489d8131044e1a4416481130f7631624b9c3b707051eee40a864f0eae05ec0c387bb17762e5c0b7874d17662f1c29c8fd08f7705ec686874d19b210243ab842f08820eccafc87bb1a6d2056204842f1012077c88c874110291eee192841d07fa05ec6b794bd1b32032429c888110fe05ac4b98869118605a46ee87bb05f655c26f1c8cb10d6473a348cc590592044c6f18bc90d22557a704c41d278d1a460bd8d0d0d22367a3ddd3551c111a46204951703be10bc40487ff0c86583cb06869119b2190c3ff89752c222204434817b085e102440481df07ee574419180b90ffe0ff488c8d371ade55c40b5841d0f763f1c17d8f371bba1d246cc560d82f63434b0696131b3d23560b583fd03ae57ec1a2860511a93cde33c8df70f623cdab09c7ff0c862024204842f03be545cb07d60f2c230b0c1fe81d719b234dc8e7841d064a220ab07c64305ee0fdc11b83232bf70ff40b595fb239d58366cf80b902f61ffc66c960d058655c2b06c42f081220240ef83f72ba2446433c8df70f621d5479b557187fa34dc20e9570905719d435892a90f1220aab05c0470305582607782f6ac0f1ecc2ad8336859336841648c58ac0b48c43ed533d8c224cf2b01c27108624472afbc55d0f695766405833507ed57463558025066d56ce00e800f01e934ae00e80f4859304c41138bc902f6343408982c92b661d5c1fe94bd02260b24ad9840903be10ac165880707ee34ac191887b2a2e0ff40eb842b100234dc21094aeab670b2c8a395ce8d230ff45c086911ae134ae165812d1c39349e33195b285930b24aaf48a19a4e22846955591890a1382abfc16f177554b61178231057554462168307878a1102164cc592bee2f240898de30592545c6d08cd90eae10b43a68306a93705ccaf74307aaea3664400867707fa34dc6b794bd019214e443d88812ae222dc4648869027e0bec1835355870e011c3ed934e859305ec1648d0c9bc7044c509c4092bf1284601f80f4908f1a4c3c847bb83ae02e402381e7030621ec0ab947511a51a460b5910a85932f2408984092bf210b422083b30cee0ff40eb9575085a044c20482d91b3e336469b8da1156e2acc3ff8643064a05ac8e7887b10fe234c46182c306920d143dd87b9046e0bdc05c82c92b220bec133951b0d22020c423823e8227044c64c4983888a54424b9c87b11022324434837f293604fa42ec195039d13ce15d84f3057d044e0898bc88c131ea43fb41138262089c4b9957f022614b620695410a5a275cae683952bb114b620695410f025734114c2ad0f4105a61a48f290f6e061c3278816822705ec686813112e655fc11480f9022610340638de3080214b41e8952c822707fc063840105f2284c5088c57188a4d54320853910f622044c7886911662414ae882e305ca140402b823b07aa0b1c304811313ae21740c6883902a705a40a9452d83ae))))) (q (q (q (ReplayFast.packedGroup 6 0x472a302c16b07fa232c464886b2c42442c6d1432198ba327411c8d3b064a0ed410d8c1b297a2f341fe94d910de10ac08f816b03260d14afd88bf0c0a0c8245ccbc911720ceca75821b1bc6235445e959d182d235619d8d3691730ceca75821b1bc622e42048c35064a2f5c1fe88bd02d6538c444910110d658848858c5a917353ac6f1833b116a30d4192821b17ae52f41fe880129b222f469a8ed9269a10ac08f8321081a588245ac33b29d6086c6f18c5690df55d445e886f18ba2f3464e8cdd1a76228611c82c5064a2352437c86f16d62e7c5c288b9171d21be69a94d92b7621bcb068bea90df0ff440094d90ece2fec437959d18fd21be16e880707fa08e4162886f05c222b445a910121fe390cb1481eb0ca622825fdcbe32c2a2feaaddd5bb2bfe5836ace8cb6abff57fc4168c9aabff1d9c1fe8801105a0b144378d389a6b2f5c6128c29117230d262bcd9d178e315c60a8d352b9f0ed4ace433b9a1a0cec6f18ce8a69b57fc62e4fd78776315a19dcbc91b4220046f194eb043610a46cc95cf081a4d343ab8c5907fa110440394d9182e2ae455a8d6f084e199c0b58641239e58c443d91011c8636bc1028d8d01fe0634b0682c3059e0b2c469962f19b21d4c0c387671f763f5c19d85bf0fae3f629a6cbc91bc6573ca0d94eb18b2241e1fe8429081a11044038ab9156a32649a6816b1f76241c71a818719b2047cb15882b05a658b2b19c239208a4ec69d88fcaac631034403823727ce0124afd800b05da0c8c02c83f6ac5f19bcb1685530fe6123c2ec560d85ee052c16e83f706620e24b0680e2ac5b193c8cf8816ac5709f43c6831a920f10341628fbb030e193c40b87b7120e0b82affc82d18b556ee4168c18ab3b0c940b595632a2e0a3caa15563864a0ff40b594e32ac60d12a8bc427032656ea908d1bf0dd648426f1d5ff227653ac10d82211bc6343421783b308821034b1595169bc73434a75821b2bfe19d42178827227658b46f1840d182e58bc211959cac5f2f243ee8d37064a335c46496209bc71f7460b962f179634e466d841d19ae378c46885ff111e4682b11c7ff0846588c5cf8b8519ae0c949ce88caac5f336460b8bc908461f743218d371bc7378c66b56058882102460b96052c5e3362b02cbcb1a7205acb02562f9792588e69b9623193158b689d95f9081a58ae60b8cd91b3e108c8d18bc92c4b190c8e7887b2202390c6c65623858a0ff40ec841d064a1ffc32188d3284221ec4bf83cb0686442aaffcd0d1b4257fca75822107665894ae7840d2c560c94b1194e2ac57086c60b5625878234dab10c87b117e5882affd5ff29d6573c686821b044258945e68c1b1a7605ac1db960583263f2cb029010ac532e7c6908641239d589610d8221182e34dc192840d29c60edcb11c88910d623045e4962187fa05ac8e783490c5e1edc40b561390f644048d055bbab76538a17dd1011192234c10082fb06fd22e63b3866703b20c942108801273a0b144c88889117157feafc840d2b9d57ce138811f062d22e645c881f2c260c0aa75c0bb16a54f36192939ca74716ac80040bb82f602ea9a6cd0d04723262415c3f707120c5a089d3a307ed02ee05d842f2276044c33a88270fba20aca7548bdabe657fa089c0bb1012044c205842f03ba446433a882723361e0c3c493750eca588c89d882b234611041d9934d11794dd60ee962499d333a462c534da6ea305c9a68cd91b1a108c332819526fe394c0b193cd2c41589e0ca8a60aad3102cab45623817610bcb11938ca8973034a2556258cae530ab11c82b0226102cafc80bb085e11041e187dd227653ae6868c1719b234dc21194eb24fd58866cc85391add587e24e8f94ac3b107ca75561b885e4e32b0cc6d10fa522f69ba88bc9fc30f041e1833697772eec7f086b0917b343464c8c1719b2367c21188bcaa4301aca90809caa371b3412e550d85fa0fdaa43d6172b1d4e8600e8331274120ae10b8112873f091ca43430f8876077440484192a190bf61cf830e822704c4113882b05fa02ec40a864f085e102407e8df70882044c145817b0262557ca8891a3073217dc52d81290a3e546c270808729ce3b9aa8dc0a32c32026a415c131044e02ec21782fd08121104089828b02f604c46fb95110732296c094882b1e96546c3639522aa37044c04394311b3120ae05d80fd1bee10bc17e840902260a2c0bd951108820e5c415937327d920ae05d8df7085e0bf420481df02260a2c0bd951108820e34a58839914b604a407f87e91012446409880810b42026c960801310561d54a8d8bcb1a1e35c40b580c91e51546e5e4951b019235bab0cc0452bd9585e00e8017025d4c9688a93250c5935ee21181071af53f860698021025d3f267e48fe105223ef2af6c51f09b1557e21786c12a450bf617e955e861f056cada42fd85fa103405d817b02260a2c1879510a92333fc2f08d06861f03f46fb81df085e11041879490ab6b1ec419b53f5864a107c9fa42fd817604c411380fd0f1e0bf2187c809071a0e641fb830f14b50bf60bd811305160bf421f80bb0262089c07e8df715c210bca88949190120e341cc9490aaff0c2c1d854d983ae07645b554a1882a4f329c4c19329b14dfe0e595b1040102ee6d0817b017634320bec651082a03ac0be5255819254e45c0520780f2453276ccbd70326) (q (ReplayFast.packedGroup 6 0x8b401b80a906c539ae3698e6a86cb001c24b82b1054e0fa41f7806d235e4bec1d492570b860d949a99648a4af399400386d1097239828d7c6d1235e001a91ad235094612bc73e52359d1a127474051ed894e128c74c51af9cba128c73050fd80d64bb2368c2b51cd1001e15a8e690da20ac4153828b000d01860a4897a800f441c1f483ef1c7e395436e8f931c4246bc4a7912f246a0ea473a837723da49dc0308e5d1bf6001c1b2c4cd0b8643f2003ce65000e39642648d1c800f00040219323000e495c70585611ce20d949045235a37a203431483f50c3e185c11791e91cba113436691c2a35f3e4c7108809045e5a1c73a91af1cca0ebc2e28e5d2cde1fe2368c2b1054e0ad41458807045e23844a68e691c7e395436e92351ce21b44b438e75235e39949268e59226a1adc2b0845d0b1a00ec70551af8dba48d4738880d235e3964387894b0de65a2673687971cc15a1e36e92351ce21c3c38686b71cb25a049268e651cc24ad4b42c7971cba5a0e37a8e6cad032034405822f08961b4c358567f8db61b74722567d8d6e1ad474451038d9e440ab3dc909110a459a912c6b7093a4892b3cc6eb0dee0af2b3bc5a50dca1f92241c0670b56120a9abc64d26ae167ab3ac16d27064f3ab39c42f104d59c60c991a1076e52fa4b5c4e712d559be1b99276acdb0dcc883927692d31ba44b450c7a096431c685c3431fb9228611c88a08187030c685566b84720eec8224d478cd24f8a5a0c61b0d0d2ce66a38b390a5e2d026a3c53d0a6e351aacbc4072b2d3f5e7eb8d0a966714ec2a08b32abd7005caf5566987ca1102634c83118d1599e0f4946f92521a02939c6310cba49cca2451038c8a17bc8815305a8de1d644069304accb3e3493e8204acc7473c93e8e42acc310e4412547f80ea51fab1dd63b0a4d0a16a93828484870774aa5861704851dd63208774a7df18d49f747fd80721ff2a35c3fd28d557de19a95f6805f00bc825544d8cde5132a05c3fb2815504e1fd9412a85f01eca174411882205d4a5a836eabb30784aec565f883e109c65e4c39a34230e2b2ec5c32c89442e337910aacb73bfc2578f1aacb310040f6565787b20eaa9a1c2312685595697e84daaca73b9414790729827197c330865d1825594630f8524ac9f1b3c23b564d80f24852b25c32f0f8e1ed2987c107261d592630f86290a51591e33785d0ac8b01ec24a5643802a002c07956418dfa1ac2b1fc04b08e558f62f58d5eac77491c24a50598a224162844c29d051e4222121c40f06b6090a3b5c693092910ce31186150b350a168aa876b2871068e9f882850866068c9a7563980b6265ab1bc01d001e03dab1ac159030958c69f683571cd236e414b8e3eac5f187c3148522a5671044959562b8dde5192b14c5eb16754dae2ab936aac4b02240e851f3865e47cab11c4870dfd588625b90d2ac2b1b2c029514f83be453ab06c637131d58163668760abff4ea42ec55bb9dca0a4c83952598d9249643b046c38d861b1c1b453e5a7ca2ceaadcc6c5259d56760b681ceaaeb10a42159138aacf18dc3198631175d33a63088ce8aabf413483a828f1dcd54360c295b8865b0cb4a86410d8d2e0432a86c3ef065e547aa75d1830b9d530ea618af4a56f08bc95b54c395be459c57e4b6581922d929f2c52f1685092e125805295632ac449d53c981ca009a9b5c32d26d54e9e36693a698871a4c62153698f9e0da29a6c6350c6e18cc5db51f38f8e47ca99ac5e30bd6353a995c00d001604ba2c2c585279105e63e38178a5c318d431b863117814b2e1228760a56f08c415c528590d6459a91ed0e121de12ac788510ba56e148a83fc6cb08dd41663659334a083103c91e503b80e2010c04f4ed5910e08125b4c0cb018e2da21abc35725953b4e404832b26d13b3e76a903b1da60a4414e8ecea0773b5414f82951d9d3b4e769829720753b5676a9041051a0a647675041a0fe0a3c77c4ed5a0b241041498ed49f9317ac61e4ed99db241bc83b829f1dad3b6676c8ee9052a3b7a76cc2970526423a748c4950d3e157a6f1c5e70bd635326b3c6c726c534ee20881dd1a6b44649f283f699d318542914c7f8bce302a62bc661040d2fee31a86330c62359a5f5c9071dce070c7e94b6ba02a3b9c0db8fd29577178c2f38d7e920f423476f81c51f9516b632e85ac917b005499548b98d561a843fd42fb8846076417d48b58a5218b42aa95ac9143033cab391668643033c74843079a1a53ac11083211bc610bc45a88a108120c1a450cde3064244ec33a919b0f061e24a75821b116a10bc45e83c511421034b0248a1885e209c3ee8c59078a22f4a6c94fd182e22e44508cd8917310bc413880905ba506caaf91192986193c0c383471f9122862119623179634e44508c9a916b53ac11083210cea468c6f1913b23361e0c3c494eb043610bc413880911721024220839918b2305c45a880f05ba2aeca61864f030e0d1c6c681951f5d23562118e429173378c190913b29d6086c62c91a319d2305c45a941b120e2f2245ac8b50846336245acbc92c4a367a437c1df2a1a084a302d28520850c86190822129d50ed6a71888d11761d9c13092e12a2d0c861908d0c86770b141814321867653ac10d8de3116a22e462e8bcd183634eca5e83b5064210244378325032618141bf486f84be098466e842b023e) (ReplayFast.packedGroup 6 0x16543e08e0b0ede1e5a2cac1110da60d8c2eb96810de6151c0038f9706721c342ca80a50f2d1f0608886d31016201c2b387d11ce11e5e72e8e551c7e375473a45959ce21ad472e8e3f1cea01a43d2926923e21f022a3c3630222151c26a8e688a8f04441b18547000e0144314861f112a02822a3c11109922e521b1c5471136151c72e822f02221b4c3688e3f02225a0437a889f000e3e5c6dc822f0da61b4438087971bda187c2258617101a18a41fa91c30b2a0d742a386d50e1a016c1b1808d10aa255441b45959b72151c08896810b2a1bf472e45958a8e165444dc89b1cb916562a38e5d02225a04369844b0e1a203431483f50c3e185c11791c30dea227c72a8e3f00b6265c73a454788f22034088844b10161b4c7088db91bda151c08896810daa001c7cb870d0fc6379401585950f2e47422cac6eb0f3239b22a3c1112d021c3400385951a6237b47348e3f0fc61bac6f28e6d162254d48f492df11de382c48781c50a8e399427884d122d534c623c8e1b1b9516562ca8db90e0211e408896810dfe001c7cb870d101201743cb8d311bbe37b4046802b1c0937b600381391c09377e427966d1bd934c60038e4d0fc62c446ef45959b7238fc00381111f2e1c043cb805d2d021bcc23c870d06c639d43f189971bca395409c91e10b290d8e38080070fc60444369870d000e00ac1b1876f1a6137a62fa86869bcf14dc6ba4dd5852a4ad2698cdf11bbe37ccb1c8de699df1dbc2cd479781020fcc1fa83e92c6254fa1adc5f1270d04463cb811106b639f43638e611a621c34003880d1016202411787e31c4e37546f48e9509f22a3435886ed0e2633bc74b47978f2e044472e47979cd21e5c226880d101608bc36696830d611e5e72c870d0dae39843cb86b70e0e253c89784751c1937ee26680a0822339846988dff02221b1c6ea4deb828a55226eac80d100e1e7c3ac41119a62389c6ff800702221f8c6f88deb1baa001c4b38de51c7e37ec00382971b7201ac7124deb88f218a430f8dea822339643c9870d1cd21b6c0884e2d80c604d47254e27901a201c9aa4e25828a3d2a711c6292ca1388603189769c371bacb174dfb9bf6396270cc71314321ac2709c5f518b138468f1962e9bf739846fd84f91c1b001c702c7e31bc937fe23c962e9bf734c40038c489b8f44ac3404ce782aa3f12451c00f00160e540d8476f809a1dba386c49719ce228c8b5870d1b8e129424f8e809b8f371424c8dbc8e1b339c24b88a322d61c346e08e7d09623a32698c0070c52185c3f185129147228c24b80070e521f8c00386290c2e1d3c7aa8512914734c4673870d1146372a698c70d19ce47346e284ab1d19339e673806b0c3e1c34314852499cf125c0039068930708b44c1470d892e1c346dc8b95800e48ea386c70d113739a41adc22f0d8e1ee2003c6cd000e0d6c1178e5d0da32034405844d2c81001e0038db906b60aa4734835b0516203440584ab1136112c36991e30da25a24387489f8f2e39b244dc35b054a395402e828b23fe227c74481c9038606f47418e0f1c4a163444d489f851612ac36d805d1c8d0d6e71f800706b636e23eccdc50972371a1adcce706b61f64255805b23891f661ad9107129a229442a889f225e339c36e87e50516202c40387d91a6220deb408b950d6a39c23ecc8370fb12e5673084bd2d0a1c2a3ecd67d0fb212f425b8e808fb3396436e870b00b600c45ca808d0a7239821adcce706b61c3625e8e6086b70a2c3f28ce70fb21b7402d8939045a396435b88371ce21c3435b80310886253c4aa912f10aa2e549409009011a13c42b08e0b009a0d6c0c4814f1072040c05e8dfb070e379241bc80b100e34c23eccce70fca0a2c406862910160fd430f8617100e08bc22586d31bfe16548e18e75106e34c473845959bfe39749838e710da6202c403835d0fb216542c48e0b038a39926ffd68100b625348de8dff1cda1bd44bb8e5c9bff24e417c8f511bf639844aa885500b637fc706808d00563812706c1391c0b25246f24dff86ba0d6c7388e0b0d6a00b478f9109011a379472e8131036e01dc90182091c4137b642791bd255a25a2698c35d2c31228e4518e9299cf1f941598e68973b06dc709496d8df21bccb1748a3894a3a723f2c3e907c211023dcc80d10161134afa46d1895601749844365889a470a1b1c02b005a375a1a0c6ef057d0a9e2c487d0800f202c1f4880907de0a9c15880070da20d941d383412af20d8c1f783e9074e187c40486250ba21fe21b1c497075e48d49be83af246a162c72a8e0b037238821a0c3650da2001c24b82b1054e0a2c1b18ded246a187c31285d900860f841f786d326fa11cc92685610b160dac12e94a1068239ec71881b91c310d061f083ef06d60fa41d383411c82388c73b8e0d06fa16ac673816b17390d06b3f87b91c3639147028e4f06f216ac1a08ce68f730ddc3dc8e2d1c06389c35a83410f4a25b493b47b99f26228c48b87b90b5606e470847b986ee201c0dc8d3119ce1f943dc8e169bdb187c31285d907de0fa41d391ed1d1e39dc7228e271d2e0dd497c436386ca001c24b80430c3e189403883630ba64d4c976964886c70d94368800705620a9c038844d092e010c1f9862907de189411792bd013a052405b8027029e05847358e59088612bc7148e491cf237b46ff80651f26))) (q (ReplayFast.packedGroup 6 0x51c02c489b8a42202445c8ac7155a226c2fb8671017e445244dc89b15131a9c34c8a890eb92ab61128aad11361a9c34c8aaf0eb92b1e5638521101222e462b80bf08a1315e44d86a70d321d6a56ec9bb15712b1e33a8520955b2ab4290489b8a42226c556c6751be62ae471289bb955a26ec5634aad90662b0a44dcaad023a14843c78521113622e455c85db15ba27ac4ff86370cc21a0256ec675089e113429280ff1276440452189ff0846315a44dcaad0a4222e4336844d0036113c44d8524955b1484556821f1c092ab64e18ac313d62ae4009802113761d5c07a8f5d01922a32504c6a10d32113400d8013089638c24ddc83315a1238e29088b911c61a1473248e38cda113c22685250036381444dc1470d0a016444d45219586148435086a70f2211342278add137619ac3238525062a02fc88a8e61000e11342258e5d1c6e39644718e3e93772ae44188ab90d421a9c3c88f8915ba04c42a085210d32009400d8a0913763e4c3ad8e250cde06b4556819520252b7635086a70f22113422789c3023e14943358ab90b0b20c456c452195ba1a9c35085850a4218846ff87909c631c8c99c4dff900e1a9c3508699004a006c355842b081a1d7416583f708820c5c1c48fe111cd161635086a70f22113c2268525023e201c6ff91150c9238947c4822688a3113c2258451050e16147184fbf88020c827c9c44f0896195407885129f1311342278677025a149245ccf9302623efc2258f89089a136426d86a10d321c8c15782b715b2113422784511c0a19d42178df70a4a110410483db2c8e0e9c45c4fbf9bda2ae44188ac29f273e4c7c44fb7878611027c9c6a10d32113422584db09b21c8c04c89c2955f1a9c34c844f089657842898a898ca61d6a4ddc44f08962abc32987572bc2144a4d8c9b1137614dc54440e78caa039a7c4cc2f14f53e1e0e18fb6936314d44d84b398c6e39f2554c3fd2ce929de0d68aa9032a3e224d6c9ad137614f453b49ad8a8214ec4d64b33967214d45994f51889a112c7a89453093a3e0e2558efc9ea3113422590c9172a438a78fd3cf02da540a74bc4970bfa30ba74ac0bf25d539960ef8e649253179c3408929279d3a3e50c8a55047228ba746c71f01392a4631a863315213a0e0b796709cfb1a04494946a9cf7221c3404e798846598a73bc1972ce939c61dc8239064a57ea44fc44d089e19d444f4e6d817259624eec6370c6627720fac2170856077401286ab08820f0c7f083f70586006c01281ab0cb628bc4ff8a6714aa064c0ec841f23420c941fd8e1f03e9391e4fb8221042e391c7124c978846325a735d101261d391e00d8021025e1a84353844d14df19d43c88526946b10f41fb4a23a96611024fbd0430e9a106432b82211c8e07f413682170e961a8400d8e6b2a82110421489f7144639b42d0871f2b3d288e82182210832195c72381fd1c4a163433785f693ef389432d8ab913ee4b5461749f7935a288c53789f7234e28d2735d0430832195c1108e4703fa1a6400d80130d560d646178e6b2bf2026c53d8e6d889a112c26d4e6b8d321aac1ac8c2f06be113422583c514f61c7c26c4e659012558272ac1eb27d615ba073c0e70a25393e0c983b71f0d393607392b29c93060c2ce4e47802600843a5874d01ed391620c81fc9c830ef47c14e1b880e386a718c64f0b3d389e32785989c4b201c0ee86572229386e19583bd06d5384619583bd08520e9a4d8c5411361383607f82029c0b113400d844f004219d489d91c89be305b4b334deda5ca37b4226801b089e00843088525141e1e041128df084b70ad412d4ded844a19ac226801b089e00842928ded227637c610f812e9bdb19ac343864915bb37b45638df115b937fe00d801323ea01626f9c1dd0c96226a6f8c82d15a137b6561882d15b1379633485d09bbf17ac55c4cef8856472a617cc2f089a33bc24d84ad213d33be617844d089642542509096985f112c6178cee9bab1924698c6690d0d33be22690a0985f42a424c909889071b942414acb8ce218b255fcad1105e2af676e8ad8955f1a9c35086990d562b2c5578abf15792b2e5658831105e2b1a565cacb10662b72507c66b141d2e5625b955896ef103c12294d7222d2dce7cf80c927792cbe226844b28f90476226844f0cee0472593c87f123a15b208ec11d0a49265e56c896d889a113c54685350cea2b0c44fc77d0a45226e404866d2229117e2b4845e912b11d42578b2e871f0e3c99448478e5e1ccc18e48378d261a743ae47d182de05ac5bb47c1985e05b45b9479780ae04dc25e808c8e1b42ac14d908a8c531cbc42387588b2b1924afe454780a2001c6fe8fbe86c720bc63241119abe20bc6ae40a598c620bc63040079cc2044400380510c52187c1b180a509a62c9c05040a582225a044b681112d02001c386861f0c4a16540528c53187a122c2e740a58222151c05296810f2e1f0437e962e8f8338fc14a8e548f2f02942a381112d021c3437a86f70f2e39922cac1112d0216543e88e6c8b2b1bd43e040a58b2a0d8c08886d3000e185c31280a519dd1f463e8876506c6001c08884c920760524b2447d18eca58ba2cac36302221b4c225880d1016175c70885948f83397473a85a51cc9165608886d306c6175cb1781110da60d8c8e38e6502221b4c1b185d72d021bcc2a380070e1a) (q (ReplayFast.packedGroup 6 0x812754c413102d3a6624285249d2f209c71891589cab18f40b98e549077065441d4e95923a222a747c7890f061ac2179c2ed05e60fda732c6ed0f621ac21bac37906ea41f21bbd01b06ee403272ec0110032026a72cd2dd12e125de251854323a625da723c0ab008e004a720c06b028a4b62718c6f30e5e062a712c72f0dea1ac209dc13b21f607b270cc46501da144a702c54f0cba16ba6ffc6611daa1a026f6c67509da1e0c2944ddf8ff63b4c3fa401380264412208c0130821373600994b49a6b004c69a4d3b802634ea6b3c0132c5905d60098174916b004c45a47bb80261eea0cec0130339312e009945e985f004cad64b2f8026483a563c01327bd2b0e009924a957f004caa34abd8026525255cc01322192abe00994788927004c24941218026048242dc01310b52a6e00994729523004c95440938026024a4abc01312ad2a3600994069513004c90f4a7b802651a253bc01328b9299e009947094ab004ca2d4a478026450a071c01301c5290e00991ee945f004c8f14a238026467a49ac0131269062e009818a8d63004c35840278026009a50cc2b31acd283e2038a229413128c8d48e209407011403884c9092a175c472847293d704dc8e8421180f208441d0914a84b7010c12d49dd8b164a2a4e4c0472615270e11382090bb126ee02284708e571cac1d582809363055498849ad9016185c40386250fa61d8c36785989333203440386c10eb10a9e40588070d9e0a9a3ecc7d9097a12fc74c49978686375a4a3c03f00e24aea471c0071c7e38dc1478db8913f1bb43fa489b8d261fd2284c1fd0b32166c02586cf0a1211ca44ac16d03d121b640382dd07ed1f4621795bc8f830fac1ee83668dbf08e417140e1802603649e440d58026038406a46b98fa21f02357c6af189a178c62546af8bce178462846ab80261b3404946a7801e48ba350c91d12050476336882280431adc44a40138026272455c811d283a008234cc08702811136214844c8cef0ef48bf4585885e576a073c42b2239004e4e48ab901ce1d34009445190da1a02227c401279d11361de92c8889719bc2ec43c9884e390a135c0871ca507d692888e3051a55b2073cabf137500960ec8801084e3732010c5851585006e08f831a802704742268013089e148c33a801b13922ae40108ac28037004c4e48ab90036150401280e713850096009879307920094557401b823a1134227852300261e4c1358aaf0d4e1a643ad840d0036283c4e48a091c8e57e40fa426b8f26004c22583c90036125c278811d089a04c40a5814709ba114413590ac88a31134225801b09ba1a8434c86b884d7112c228826b209619dc3558efd1d524a7488746ab8dc200bc8e84677889a112c8648f071f56443c01e805723ad1146226909f0896114433b8ea90dbe3b6a33bc031128d114684086df1f51006e00d8a7a804b047422684508037004c01283c9023a113400d8451828e149a00dc01b004a004c4e48ab90d4e1a8434c8aaf135a195420589991ea1006e00980250792006c95e43c9889e112c5448512804b272455c889f002600863a5889a8027272435386990ec2004c53d8c2f017e283c74b85fb0cde1142009c6a70d321d744cb8a47004a004c34c8b2f04b2412c4e48ab90cee008407d86a70ec21aac5468a2f13d63a3c067893707923dca355c0130d322cbc12c904b09ae1aac56e8e8e8d571abc35386a10d32006c35588e72ca638624cbc6770026008407d8025145e270c54680cb1eb919de4e48dff15710f262f38a9a804b26c4110844d023a149c08f844f0a4619dc353869914061d74597801b004a004c010934313922ae44ee8997151a0f2452149b1889a047422785230cee19d44e48ab9136228644e48226948f04743d04a0f900e20244e4889b157127fe25184bd1df5272608e8a0e8a43594c825411d823a2ae4111811d1572272432385210e9e112c2278513044a57824e4c9c9023a2ae46f6801300421a14341822501ea27fc501c6a70d321d824ffc01b00b244544fbc3e107e6001c17b49c9823a2ae46f686830d0a148400d80130042201c3a6911501f60162471d06f0522423a18fc54f02da0c7c46d411d91c619ec4ff822713fe2af441788e3023a148433d844d004a006c227802113ee27245018ac7025e291c29281070cde29da4ffc521157e1e0410b842d03be238c08e867b0a421a9c22680250036004c355844b0042201c206879f0e9a566416b83f71fc2026c26e8f5114f5238e10d8521113e226c29088e3157a197c08e8a910cf6113422589f713d627fc52a85db1bbe29ec3cf84d894ab1a0473e893b14aa440456e91a114cd2a4633d8a9113ee277208ec8e3023a2a3429b89c2823b148408e8dff913e19ec50cc9f71135047655e867d11c6148444f80250036004c010889b151a1e0408e852f148629ec5979343079328644f58699004a004c1e48add0e9a295412e8e8f030605ac7dd43c993fe009400d844b14ce06aca71819307720984444900f2a2e21ac27c83c903d937ce79284f91f6537c60c481fc98af3d841488f56957b2af42904add880e390256cc0c915a3179c6f84ac78f021482556c2391e8d25b632f8e7c91c714843a58abe91372b644178ad08a431484404889b11c6194c74a48e391c62b7244dc52111c6226c4b68ab881cf113c22580e69173) (ReplayFast.packedGroup 6 0x1aa43518a6f2451185e30b8619223126fe3228de886cf0d9c4df51e3846208bc54b51e18c8a4b928ebc72f0f4120f615f8043057502a61d0839b07ed017e02f80a9107947461ae8948a39b0cc4a1b4fc180fa3f02830c04509a641828e5c8e51f1d27ae25289eaa39315544b551c58c26121493791c3a2f625ec2e8439d85e20bac1ce506d801e002c0d8470d8e1a412a7efc19d13ad3d4621882cb062e09ec40384171ea2038c0f094aa9ea3105c4038431059602fc8c08f509def3f7c0db8ef6958f10c4563461d8c3a41b2702c5dd1c090bce00382f29c33195470c48958c7a225222fc03b08bd2e562578b948347259c0d151bb81fe54a28d7c4312be53f060038fc0939f19144e74e65846a39928d4c0412661469e20495408cef10a433b49b1808e26c2710c4a31c412a6e1f28a9a84b71b1c12d46d184621b4271bc0071c6d0ed620e83b4a323201c9ba482b886220aa348c3cf0d21349e0f093a0989710546934ac7ab82312a1f6c66f158d068e37b81a2865b0fb4196517f876e558a1c1c6c10705424e0ee9302a103001caa544938d46124a197c40324a505e6197817886af001c1ab507b885255a266bc41f19ad2af621a8abc95370fcc54d41e391ca4de40f181e109220384013846b23753d5e33891910e7e403a727c671201e209a542cc5f1062319a50eca1d0c5e2a14418836718ce19d471f4a85950a28743a58c5e9c8b19c471fc40d085e3a5a6edc3330f692a163198c48949f154c2f88f889493201cb084a3b8cde574a50ec63518c928161198235101210bc1fb49f9900e526a4efc6a30d3654b495b80990e4126de8e1899686cf201c4cb91c313be265c7228131003e376c21e842b08521d3471f87571eae02ec54280b925360d9c50e8131136e20c46988a04936f008c00c81ab1a7a27e44db8e4f149d28762158a49106228ea4efc42f132e105c4ef8e4502622872836c6230a2a173a7abc019003e083c0974a1d943a089a4dbc9b713f13cde33091a69d1b0ff45c04e758be6488272cc4851cb139161118131228238fe119822f081a0bdc4cb4ddb83be201c8d44a858a6e15045424d31a01221f6083887c95ab05ac8404367846a08bc2078366959b50d43434ab59e6e4972551c08b054529ae3ee897094c719848d049df83be277a52fc5ef1a61296617f9072949b031c0f34a3f89b60adc26c4a338d461a6c1188011003208bc04e8a2b8e420af24efc809087644624eac9d513be29324fdc6571c89265e4cb8429146628ac215842d0032008c52c83c3035608c450b89fb147e09840c9900c94b31ab44cb842f08521a8c3fb8a33085a08c452c837794be0dd41bb901086eb0df41ba906e94bf424c1ba901a94b3006401181aa94af08944e24a339466265a528c79f20a128ce2148a62946329ac4178a5e9457265c21689fb1456265c2178a59085e10a453583b70326008c00c842d03562942515c997145610a42158a33146210b400c80230356064c214842b14660edc528c43d202128ae4cb842914ae298c20d8a5110020764192939d1455295e4cb88890852538c5314a0d91064f0a4f6d54d10f5279e3f0901a938b2ad44e28acc939f17d49724997932e273c40489e7138a2ad24f3c9cf100e2b324e2c82f15a9265e5158a0d139e004400f917f044a088c07989c5137e294411789e7018e55444cb8dda938b201c52b89c513da031c0b58dd6941b273c1f08fb7139e0f842208a0d0d461a6c39389cf0c3e202431282310d5a0ef43fb8a171cea2b5453187e11546485c4714a0d939e283450b83c32a592836118822f1cd238dc1488e3e939f08cc11a89cf081a46ba4e8cacd141a29424e7c0bf2232273c4e84e5da0a641ec1478eec941712bc83649d18816101c505843f14a20eec01180110306397411c89d11f9539761179044952f411476f828f20dd28363de8a969417282c50b843f1419286e32195e310252836566952d1436283455a4a1b8d521a6c0088019044a027438f875a941b54b44df86a30d360264390882f291a2b52505c231045e282c50b49cf817e273c88c4a0b887e0ae24e7c40b0022007c09880f3080e08c41178e5d087e4adc5058f471eae3d6c14689cf141a286c19f955094174adc118822f1416148409c8edf1da20a3476b4e5d887e3a340988e5c9d1b1aa434d875b002204c400c8e8d2a59470e1198235081246be05f83f6a35310b42069118a33f1aa434d875885b710240088233045e007c16d49df82d6277a8bfc0110046088c0c149b7936e041c51d51438fc225ca698c6451a6127560b6816f13a94506008801f01e61d5cae34a1d83ba201c20c911893a328740b589d0a25719b4a20511587b20e9a505ca0b018e273a4b9c32512e5443e5489188a03f1fb43e846ab88620b2c18e81dd082a0fdc19883330d56036c07580269717032c0648b8a9fbb3f74762901f03863ed27eed10f1d6a06f47ee510f837206dc77a510d863a024c18b510582f62cda090c31d2b820482850c015001603d2847c66f090a48a2840d3831f1939f633086370bd639f283ec7ff0c762362834c6392b4140eea058888a01f1fb43f386b0a01319849874f93818e56544a24e95a8923a547214f89890a591a355c2cb0d553d4616591410d570c5c35582f69e4b0b2c06d812528553b563369672997344ec65c4ed3a97e)))) (q (q (ReplayFast.packedGroup 6 0x273641084c10bde24244d385db0a6637a44dcc22313b5269e7ff8a80921313042f78a990982176c4d38de9134e13042ed88211352247c49188fd110a2b3c53c874b201e1d5c2278908935318f426085db1539269e11189e8921328a429f8a2091ef041c6ee4141883a064c08381408983446433488210892111c4dc822309821a1c1128a5f0c5e192410f88f703ae24244cf89cb1366271c33388011efe3a12484c53313ea29f453f94190cce109c2028e4e91ef41f44ec44c19372446422484470982087c112899d133e272c0eb86410cce109c40088db1d2e21ec0c991cf13522b744d344c193724464334821f09e23a3c4f784c113e22dcc56d44c189e227bc2218449088e200426081d7019213f447f890911b622143338de1140113064008821088611242228447139a27640ec86670112236c47b84c123c217a44f049b9a23213c44108233044a088c4f789b9135627045678b7313d126e641089e5158a3b744dc4ac58a663b7453a49e5846613c44f78edd158a26e44f28b738886111c5b949ef9c9227bc3208a8e9c8f11242228e46a33f54cc390519191ca078c8c4c11b1171450655385e514f944668928a8aa21f23f48074141ab6e0502882c5e5154941f6299899ca01f110c222808909813ffe2998a709fdb199c46d4fdf904229d453e874d14413f0e022807101393d5e27d856b8d4215aa4d5c5310a7226aa233c46728c53d460e281429d1f19243434e479776249c2d74e31920a140a6f4c643088611240b68b271d092a7e9f593ce953b110c2248e309043087c41089fc939b087c11189cc948308cc4e5482190421924723482190422b3c4e78aa5153219940ec8449088e178483e8de890432a7456787ff0cd21a1c309862f090a591c0c68821084e199c74b4821953a208452f8a41153d20863348687090a45ec30989710c2a54c474787831042052452b94c50d8a1382520ca9d0cd21a1c242917b01fe184cb23818d0c962b3c4f48e8510f644041008423148244ec56b4e9783b21124223860f112208126f4c9271bd1274e4ce930f13a61e3ca1f4e8f890a4b9489d91a30c26470a727c1d90892111c3078891110a081c09a81ec9c93190c31f89da9c8f2a749724e3f889211140cc85af125a224492f4a9d8be6176c5528a9d1c4a08cc56b4e3182da15b2712c6651bd224b444883c8953b17cc2fa8e25154a176c3328e311c7e2a743218e458446278271fc1d90892111c83e863d044627ba718c6651bd224b444881d917760f4c7214e258be638943328aa49c4b249c2ed8aa51bd3112422281950b5d359e33993e28c03021c1dd81d28aeb101c8f345718ae218042ba4d6185d60d5a6a9c7c7046134ae0bd8b5499e3194416d859e90fb032443e930e985f1074a0a4973a39e544c4b94bbb888e112446c4b2f88f24702561c07723152afe6868d810f7a367a55ec04509aa1b147ff88e5259d2ae60238d2b03092abe21883c126892a46217840d0ca629ba546d06d24852a268828cf0912f462444b4a7b94f635544198d6094f720c44168d5294ef19ac98c4897a5861f440d741db8e5e076a120c343112e0902008c0111ea129be0088e9694d3004471f4a678022391252bc0111c9d29560088f56948f00447ef41e38022078a519c0111c8d28c6008910e944700447124a1780223a3a502c011201d277e0088e308d57004435540d580220352070c01101c1004e00880128f7300443dc4411802210424eac011264927460088d6682eb00440ba49c58022464245ac01111690d9600883648f7700443dd419d802206724dbc011185d265e0088b2e87db00441f6494b80222b0a49ac011157d1f4e0088abc8d63004455c46ad80222aba354c01115211a8e0088a8c8d370044544462b802229ea30bc01114ed0d9e0088a66862f004452a42db8022291a071c01101c50966008894a846b00445114233802224d20c5c011031508c600886b0804f0044013422f85e60962032c06524f1007e94b8816802308cc0088807003e0a2c351869b046208bc4db843d0e4607d2119c0110e9a265a00cc147062d00464cb801f05161a8c34d8231045e00440fa8019044a088c16d87228033007c0088de900320a2c96091e3132e1024220842905ba28141dc8a3114d1004600f82310022238c21e89b68023265c204801f05ba281414580110032295c04d40238376071475e401f846a265c00f822f0466105c17b8223044a450200fc997003e088c88c401f942e265c16c86a30d3608c400880230d5a08bc6f486a9003e0ae415e8721092e0d9c3e98183081210f48cf89b70c2e1444278862a86cf08c41178a17003e0f0c15c401f942e265c6f486a906ce0f0c00f46a98d521a6c0788758803f1a6c35687d3142e37a40a58a33092e0d9c4cb82d90022008c00f80f5030613c4323843d136e1444315c6250b3e18aa1b3ca170d461a6c118822f05761c8426b84d5099e37a4351869b142e08c411782bb0e42125c35483670eb21a6c35687d3132e0b64008802309e203c4724862a86cf1a8c34d8a1713be1aa43568759043e56045dd8a6e846b285c4cb8409017e28146f48231046608d41178367138a052c4fc843d05710d9e1b389c4850f0a1c2fc462b8d361ab43e980110046060c11789d513a23f0c3158feca233089416d4de9846608bc968899694df) (q (ReplayFast.packedGroup 6 0x3fc6d78d94948b02fc3608409234e0b2c8fd80e70e7a0ab437893930462202c1c7432f9ada2d447cf80c910f6440410f8edd065e30445298a44865f3e7c44088b3065e334a529c8db080a190c20495f919a6292e083870318aa021c09d48db91b634cc66a8a49883e49fa522cc6d0e06325251eca3d148344ec4fa4a3d96a22f143508d6d043e36447cf8881120a032432185392a9e334c608860710f928de31d87bd079528b63c095d30f422b0c53b49ef93de456a514d0fb02790cbe162832e944f0224ac34a25883e28860c98a0782da5992500c0892af927f611186a093eb36444168d9493e336bc9d5813c93df4cac9fc49e98d82467a4f2c0f11211278e9c08dde93c320bc6ca49db8a8214dc6b545ad8b5a365a4ecd27d28d51a864ec8b510d4202ea4ecc6a113a7364c4e6c8331b21272e0c98dfe938f314c6498d091383021c4dcc2391da126d669784431a111a863508edd1b2926ae083842304d5267e3c080e691b71c0ca718cb48d4b091488b81f1141d1a862d68d8c8d2b064c69745ad905e364a260c44d2c9a19da224c0b913f51116b099166888758748d0419982ee44fa0a0c67511f103b6076814115ae112444285ad0d2a1d2c4cf8a8a828306640a0877d1581050621781990b5a110c350844513fa198450b869f0d4a111c52b8a9911b62a940a08e3f2bfa2994354922c888b10bc0cc85ad08861a8433c878f1bee23e454587dd098214d422289a715491116350865d0889269e3c18a5689f71f749c64199888613ec4d38695085e03f49778a5714621f744fe8aa5033229924d3cedd0b5a1d2c0768ad715161124442899fa2ce1d3451644fb89f6507434acad7136a1a8227dc69d0d4a185c2d644c1933e1a82223c40d13a1110e35084c10cfe03b431b8443088e16b43a98751145a13ec545414181da1a8431b87b7062e050452945ad8b5a26e2260c4c10b5a1d14260c69513721a4c20689d11532269c07687530ea228b454580cf02da13024d3c9a7135626e63508acf10662b024d5c9a70d422b0429a8751151516b62d68ace934f16b43a28ace8b5b1a844178edd15ad112607686a10c6e075c22484471002197c30744fbacf613ea222c0ed0d4218dc22484451b8e16b20ccc6a10cba11242228198924f033c71888809213139c8d241418282248c44281ea91fb1564a024573a586154c33c89a714b511a6234846b142e23f48a4414181da110c22481730ae503b60a080ed156d23fe24284e72a5d16d6339862b042506660cc925f233216d21e9c553211e139c89f8a33234903b64f483d311fe267a06ec0dd01da009a47fc909159e0f4c48489b91356197c40084430892111c5248a8b0c6619fc10b84fb13fa249c47f49b98bc62a924d5c5e3159e2b5c4d58aa4933f179c54c4909905e242433087ff0c6a07645dd88891066267c8048ad71dba44ec51e48db954a177454c43d387a61a8441788da933b19442a9899c91b70f4c35089e9159e085c4fe88db0e9626d64188ac091b72a2c0ec865f10021124223863311b624ec3408537133f08844e047cd84f208c20bfc5530ca2267c3e6817f256623ac2cf49b3a5fa17624d1c9fb0cae53a2495c7f11346534a1e9c9e912560f4c5678ad7135f195c53349ab8ca2299a4d4c777203d269e28f85d8934714542ec499f8cae154c3e6817f133b17c42cd43d387a62a92496c6570ed524ae56b86a110663b74560492783b2236a1e9c9e9124e0f4a47ec8fd12d5249e0ca890887a71a841e989e91213085c4fe48fd8aae1ab247cc64f14d11e3e33c8a9087a71114224865d0b5e24b444881d9040a0f4c723862f0c6618d43c748218cea2a423c7c2050846577c1018ad701fe1dac5228a8f0cea454a3b5c67514d11a860a08ab68baf41644fd804f20b515ae038876b0bad13f613083848983110c224844709f905062b584c110421124222822302822aac53f821f044a281c4e58665032a17942d7892b125a23f4448900f04064a54299853f01fe292c54a8ac90cd6574a0a0c21f13fa3b543ee8233098220842248141154e45040ca85b1084644ec5224141844a141426088210d4229cc4f189b50c86022476e878f154228dc29f810702822dcc4c78a5d1506289c3aa87d28d43089476a87dd0cca1ffc0ec8449088a111c0ca85b5124e24b446c88910c86274a2b5c4c1104229e455291051c4a087c4fe44c1844a23e4350864103ae15ac26085ef0bb6110c22484471366087c0b6899f0ada246449188851d0a4f3c4e383cd1fda2902350c8f90ad613042f785db0886112411289af136618f40b6856d12462214742844f138e1d5c4d144fd8c7213f4350856c91f315ac1118225133915ae26085ef0bb624242b589a713562a0480788f9123626a44dc49ab934e15ac26085ef0bb626ac80788f91202391422184470192190427e49ab9356247c11189a913d126ae4d3856b0982176c88749a78ad6242426085ef0bb620845368a71134e276453e49a78c7213042ed84430892111c2ca87b71ead15ae4848131104215ac4d38a6d135629d24d3c5330a7e2a1a2b5c821098217bc48489a70f2627342b58533151e088c3a689db144a26a49f5844e8ad7242426085db1042110c224844714da29f47ef86390b2a032c3db856b0a05273641084c10bde24244d385db139a27666f4822313b1) (ReplayFast.packedGroup 6 0x392615f8e49057133f615e967922a133e667e883319f1476e8ed82f6a16714dc29e8d48a0eb413483a8291216542d6add908a9ab319ec53d8d59105e356a727ce4f2169486e4058d6aa42f13642708045291d483e24786eb2a5d31a6022964e8b9b4cc42e692e6814b02944198c68a3eb1c1485551f1ac1e56928f7cd69187d47b6165840927d12fae7a582f6920f2fac48381c9038e3ab20edc6cb03b547a6349936ea00f189c887409f8596401c04f80432a09479e77381c11d79478e1048226a3c304b411351d188560b2c204913f2387211c3ac516383c2458a8d2c24528c2445a8cfd0a1200932c665e844319610a0689c943327e20a04a1c94e09cf7198473d9008987f31044178c3e9877423c273866f187614948a48625091e464a0edc1db0eb146660438ee4a32751b43c84df18cde0fb430e8e3f1be214928c0c6131bd24f5c2e7517985ee44fc3b75153ac2e4cac0c45141a00e4b0289fc6cd05ed44660768d6aa21f1894b0383f6a20b1564b03907da96208c2663c5410a6e331a835c0eb265654a20b9ccaf199e05cc5c8501f864a05aca414a5d82de179c52e8680a01f12fc2598efc925318dc4944fff8bd637fa7f6c5e713953f7e07e8df70fce285a7c1c4d9008a13827bfc67128811bfe24586fe9eef38fc3584f579296123c98c4f2d8df21bb42704e97890a531a729c66f0aa6173c247964b0d453946389962294ab265c52a4e4f9fa615a484c4c55882e184c2ac8c55102d392636387209c8f01149a84ddf9bbe2d22722c5150b7938fe0f094da99ab139c2918e63142d037e66a80df004d2ca63968ae902d62ca2718c0732295389696e85d89be3124411e4335866a50da495c67112552e0e5c18c0a9bcf15046f34d9792ce365a6f4c61320d5377e5af87bd16592676a31921b1339371e2f38b489b2f0cac1d84d6b8eaa1d0a66accd5004d034e3f987eb01a530ee61d851286a7001c1a94d69a8a62e547c190c88c5706943158a43016d34ce309855b1be10a861508d670df2274266aca431f310e7e165839e996b03ac64ac04113f5321e2ac87b498db00340c489fa873f10541cf423d81b608f262ac7530fad31462f38d8897770b2c17b4bb184fa1a8a5c1c7bd17e92dce5af883316b12d6e60f883318392b6e5b08ac9905e2d7a55bcc2114e720bc60f4a6f968614d45ac49db93b62d8c4198b5c93b720bc4188b5a902b20543a689fc902b09b49b088151549271e1e19598902b27f440a864f0cf61d5c2fb8aa116a2276c85449c1a8d634224dac38f01da236e34d831884db27f453790430e9a1d2c111840d16a2271c539954104da474446d81b313821d2c29b8d6c91b7085c4fe8a6f0e961d341369637208610345399541044607744038b512bf20f0c1aa82c31b1a236c4da49c793fa29bc821874d0e96088c5a8826d14e62adc0d989c6938305ec6838c51138232424e3c40d2a8247443a68ac915ba271a564c3c5126e17dc55090a8956f27f4537904304da1034539954123a2085c3a5874d2c6e57940d681f10e72088c0ee88072bf20d5405680f7007e2b2455b8d8c959317dc2fd84470e3e09d415e4ab78e722adc15e8275088e2a845b549b5982226d456487dd15c90d5621e83c3272109b64fe8a6f20861d343a5840d16a227ec1368a732a820d7c1aa8d091926314c6b68ad78472032c7a34acf8d522b921aac9fd13f629bc821840d14e655041af842b0e9a085c0ee88072bf20d541fb82c313fa1034afc874b16a23b746088ac983b234246ca8c931a5e35b419283fb1002109c0659394958b005c005818894e7088c6c689fd14de1d3410b874b14e62d42560c7790f412ade38f933521512aae80481072b351dae3b58aa4954f0b2c6254a6f84462d44537842f154a02ea537c22313fa195c5378d8d154b36444188d9482af00740ab938494bb464c30049db94ba276c6c54a6f881a19d45374aa1957636323e5c7cb0f8a185c54ec94b15331c4c3d04a959eee3d9c2b48f2c90831f1418b894b2bae3e2c243924100d6148c4fd84ef02e91d0e3a18230847b03ac013423b847608f442041998aae0662547c7af02ba157a545c08707760742543c7530e8208c2541c43128192a0634b934a94ff18b43d9855e94fb29f46844469901219e48e4846894fb1ef46bf48db8cb6510460948419082236a53cc439291929d6232805294e7334c6498c111e6e35b2538d5651f3d29b653680cb01922e0a536cc87018e2ec2532c833017529762a08d68945b091450749fd865e364a4b2c781122b29143d040ed9016460202fc0ed00bd00260768008908b03b442248db81da2452420c0ed108120e60768838865f1a844fe832f12ca236c5168a4b8f0244948bc8a76945b259435088db145a0cba524d333035928b63358a2c91b70cbc3508965043e2d445e284050c86075c3ff874f1dba30446498cd324ba031c2118107058a21ec46991010646236c525842907823942520c57712d52596520896493eb0224729496593ea1a841978b51178a087c32384051012141476a87890f0630444b287d31cc602e46f08755110222cc669941119252596273866b0c8e4d9c4ea89650172378443d910119a629246974a538112545251ed3f922b50cbe6b68a3d0d422f141978b511f3e21ec880821f225610ac3c087a10d8230445228761108e))) (q (q (ReplayFast.packedGroup 6 0x33f261fd0a10cde284401f84ef1d32027230ec61d0f3e18743bc8edd08120a2c33d83592b3219bc05f82d92a521a8c3a68227087a0ac461f880b0ab2084c31590b3008a412c685917b1be242a4555caab0bf937c62ed923b1305342e337867b0a2a170c31690a90cb215842f58f9517563524659c0c91ecd187633d840906b2566430e86eb05661b0417b83e5059e295c3c84c3f88120ac404b82f707ca18ac113461d86b219ec20489c72bf20a2cacc866f05b254a4113843d0562084c31582f7031a011404b82cf1666412c30e875314ae16fc511917b102e1f5c555c56125f11876314934d104e1f74685435986b21e7c6f880b9042e0d643a68edd156e198430e8779017e1d9420486a305de1d2440585591f5630fc29b90b3196612144478e59132a0204aee8fa90fba1ec41fb841b103e2aac6654fab885203b261fc3590ef21a8c2ac880b0e9237c417782f5042e1d3476e8ab70c3a02fc3b28409050230fc2428e592bba53bc7d48a4f0fba1ec43d48bfb07ee10f4acb4e5989ba13842f89556987f0bbc17a80bf0812028c74585211f9230fc0fc90a91c8a35a26f8c61d06b21de43b282170e9a3b7455b86610cde1024a94808101461a8c242922f0b9a15640fe92750bb617c40b18ac523522b742ec87dd1cb214dc6598df1084e108c6654cb38cc232ca72cccb11cf6404c0c98cba8c3b0d643cf861c998f19eca3285cf031a176c6ff4cb18c6a18cc6bb461d8c3a0bd410b83590e9a187420495f90ef219bc05f959f07861a8c177880b0ab2331c658855901d63ea400b95f7013a1d8c2f88e589f5319bc11e953709221762663d59f07860af489c9151087a005c03c925299631ec451a461d86b202fc3cf82170e9a3b7455b8661081257e43bc87650d461d244059529010232c41768245056211041f1841b0c3a1f7466385370cfe42cc91781fd02c632cc6f8c88b111e21dc4ca81cd103e064c6924cc7a85654a4145876517f61944ad181fd0a2a0b6c02a809100da3a2c80981931976041c7d68fab23fe3ea2658d5291bb20204330876508120bdc15d83eb07660f0c30e87dd0f5232c429b867f216648bc0fe816303a621cc8808cb3a01246846594cb185ee0b34a94828b05b2412c5fd817d0ca24bec0fe847301220b6a5fdc66117f6260c73d8681127632c44c68427103d260e628882f0bce361a30ec80b190e1d8c32895a303fa163430e435993060d64375872f0f21301e6f88b5a86b3260c2df92130cde02fc204867b180e0d6466388072086195c17a809314460bbc4ef921f150a4b440fa521f88524c4c2a9921f0bb14b461e2843d2125331e60383590172085c6634c4b81a60ec21acc9830b7e484c337840925a2410c32b89fb1446312c4ef83e50882424c1ac93410fad4b464c186289a634b9c5ad4c07930616fc90984092bf22fdc6038d310c5137c66f3866117f64aec2f386811cf624ec65d954d19c534c620495f9042e19bc40390430cae0bd40498a2305760af41e187d71be24b742f895d50bb1301e33795290b7e1024afc8bf72426085c6ec8629208627ec5118c07048a1f5c2c692d0980f27ec82182f705760f94849835925a1260e10b866f085e209c20487890f062714975842f0f06295c3608217234619bc21788270fba10243c48783138a11041e18c0716b64bb405c8d310cc232ec2218cae82033e8483990131fa2325c84f8101007205444c152eda3464bb46ec9528a5db10bc3c18a5704921b2c204913f059a19bc413844107861e244e293b7042e468c3ee8c0705160ecc16c82bd01024bb2981c5e71bfd4bb65ad866120964bec5fd92ed090a48bc26c81fd0bb6058c34094e5127d4bee2b0855319e2124497cd0ab212e587c84f52ed8cf6378c67cc5fd2151301e2a08537180e34f467c866108852b66ab38da71aea2f3c56c8d84998f4adc5ad808725ce2aac66352eba56e2d6c6f392e78cc226ac96fcce11066337a968c5d50b9e48c42a98d32a577361c4198d849a174aec4198cdf1a7a344c6858bcea57733845e98d3f1a16345295bcc5f10663192685c41d12e50cfe19f8d0a8d5719bc28c8f7684f733bc13d86aaa56b33bca1380dea56701cc8a652af8cde10ac1658409221e18b4958812b0a321ac495780e6a56319bc8fd8cef0f1a481c95885d8a55f57648a695730bb14ab61ab82f6a0fb201c956438d871a41f2956c64f20b92b2e4048acaa553515c391529d8c6618c46b24ad98cbe2b6294bc63715a14a2e6328b7d1d0a313a713c5531c4d18ae9a7819f0b6a13bc31552818bce313a93fc4e109b61b148df52698dda4b122e6d4df0b9a396285ac20924d11c3685a947f09ba13841ad870ca4f3121433784e1298a54cc9575269a65610244bd94ff00e615d490193e898c331d44b38075244d311e63a952728c92dee6308b7b1f3e311a91ac5f1246949761239504a4a325ec88792509c9317c432c434186823924a3252578ab21fda929c3f724a356d42ec47c1848a1f0488b4e499a960afc3768e48a477154c921923b0139492e6d78cbca48701140208598a47701b403893e2a46b08d4245871709bd487e0d49220a327156490f4341a2720d02495c66f245e149c29292dd0bb224ac3f99192a45f12148bd522d90de443c2e752219cae089c11e81f1239b06848e643418682392290fc7eb1bb5) (ReplayFast.packedGroup 6 0x3ad478b86bf048118a638984d7099e1a8c31495a686c70d8c6334d61905e25b232cc2cf00861964620c7a10a4e1b04242848f0e4d2feeb1e81d12c4a021c6204659885a19cc10982cf008650b43d085270e3e1d342e190b31a1642a22dac2f7148601dc03a9465057a146e376872086b336944178da6859f010ca168de7042e10b428d85b5269e04a41ac8f4b01462a14167904b1d2e135c6b04359842e146c2168043285a16d49a78123142204a420484410cf6271c15882f707d60d6404b8a4f0d5a061ca1b435988120ac417b83f305860adc33d89c72bf20a2c021942d1bce02fc16c809d06b2412c022856117f64be42a9851725fa41f431788928b6b19ec8f192470c46185427785b51bce149c2e190a9248619621c6c7eb0fe60e32699d2570ba930fe68b95fb17a9146e021942d1bce10b410b851b041230fc65ed199150930fe021942d1bce102421684410ce602fc16c867b138e34cc1ac8c3f17f60acc8b58cbd1c9233a46b48d59102e4b547729013036e3f42724cde70a2e41f46b3cfc91dc934ceafc942d090a54c45278e9721ee33a4b1786232ace176c4d98d4b2b5e0d6c40b871d1cca51d44494c3fa85a379c825828b06b22fec61f4cbda98e3c4428b907d1f9130fe2a985611dca42a47308fc920fa193c2768517102e26cc4e885890dda4be25fdc5db1a16531c28b907c86b3379c33d83590bfa3144854451b9bce19cc92382132a524cf42c9852709de146c07a85c3009642a42cc865998a20d666f383588c531fdc304935e8b0725b44198ad8859f19bc1428c752bfd092600f8a86847f1c6c11840618e5e1bac3cf8790808702fc0218519081219ec0308967047e028c0358deb01363d2c99580410e5e0bdc216821707d6478c5278249059e0ec43f587f30d461e42167c4090492085c9b9866f0cf654441b78e990ef21d343518659236109268d189a72a221b241b7423f80c202fc02185190a3e19bc33d823f04920b3c3bc93730e9a160a199c3330761160e27085f10b05167655b86611cf61a0449d91011b5e468465e458389ba1d24351847710161564995862d042e1962167c04312ce147c908927f09ba17c49c38de70a422a12124c66f0cf610bca468827134e49e43a985f11f5108fe021806112ce02fc28c84090cf608fc12484412b320fa421495a320e50926021851f00c202fc337867b04921de416786a30852202c3f590b528c90b3e124874d0086147c0308967047e02fc337851904921de433d86a31016156431690b30f3e0f1421e907312f642049f185830a4247ba124c0430a3e01844b3823f017e19bc33d85bf187e09244038628849310f420490b528ca1fcc1c982cf0f2108fe204842f234652344d38441078a2ccc3a982510a424ada030c0bf0086146428f866f01fe1d94204867b2bf20924035823f012e167403087790e9a1a8c40585590c5a34ccb0b81ab2356480c5558a4f0bb2445c15887dd08822adc20d866117f6081c29b888f132a207c6bc4d338cde085c72491c4955746ac90182f680c301ac20495f90a32147c33785bf17ee2aac220959900c20f941f4842d0d4a568c2ec92031a652aae20495f90b7e2fdc28c851f0cde0f0c39786290f2241f4a2b8c552086270a2cec06b081257e428c851f0cde10bc41389a70882018452786cb147e16e4565859d0ea619622cec409042e07e48d5913e847f010c124806b081257e428f866f0cf6548404e821724ba010402289c723c60b0ca3286f3047e3b743a690730c124d342ce90b30bb6224e4b6882f17aa338c0eb889292db2f4c68a896d1b51224e3ff882f1a2e35045ea946b064a0ffc20e8882847f19ec33780430a3e10241249521085a085c8f194650de6110415b806b013a091c3978045005257e4793828b05b22ccc3c8904b134e1acc11f8893237a2aac2d18d671bc643bc870908721065352124c043081257e479380bf0a3219ec12484412b320afc4bd83e507d210bc21686a52b46454c839871f1bce3f72839c97b0a3e30fc2fe85592c8d092602184092bf23c9c28f824906b61bac38e89a70e5e1c7c3c8435b89c213741ad82bc849309243cf90729f2b02247ca8fe7036e4092839c2491fbf1bac390c6c10e413f260448fad9aae20cc6ae424980861024afc8f27017e147c337867b057a09244d38fad129610f44bd82f30f6251927d6c67b0b7e30fa7d4c5b91596196410b92ea98af30cca358b7c987f147c3378bf712f6519252bccc31cf63002315c42f14ad18764178d768b9b179c6b240438c3a4dcc021435990622b620d1c82714ae171495540438c3a19ec20483592b320ecc33781a30102028c8ee8c3f044e173421e82130bb617c42e2862b031a37dc0218e990e9a3ea429b8c491f364c5c09a8c569f373e447d282911f353ea68258d6103a221d4435928a9d33379c5428df1a096358683982912155068e30e867b08120d64acc80bf2a524284113843d2442068ca888d610ef21a8c17793809ac319ec20495992a5202fc8509221044e544421e8d611be2121490b84dd0be241626f8c67b1666148495b8fc9126e33e230ecdf10f3e187272cc5150b8642a4685907d1bc5342e2f581108c3b1024afc83590c3a428461f8d0a934f10bc4d34df18c3a0d6433d82271be21bac39786c11fbe1e426f8cc3f21421024afc8d0b85ea)) (q (ReplayFast.packedGroup 6 0xe7c0b3809f88120b2c215910f025a201c32b809f13f1059e096842b0596102433d8fc91a16371478883f70bfa568c3288517255d04062428f27136e029638e835a813f4bf49574035805233bc8d391fb0dee00d49c591f1227619bc05f842b0596102433d8227013e121405288070cae0922052cde723a202946588b5b020202e404386610d0225044348142813f02fc165809f166654a40fc814f100e09220a7c729014a35648fa8358806b00a489d80bf234e10ac16584091c3a0f0c8878035090a053c9588e2307ed053e01a8485081200a467791a707860b2c70e91fb0f0e1bdc89d866f017e0ecc215821713ae06340a78807088e48b42ed8de715b220c45ea8d891552345a0a7c0292276469c1e18cef055600d410b8de7090a0ab43378cb103b6137c2ed85f10b0500d6204802919de469c1528bbb017e0b2c70e842b0786443c13991fb0dee44ec33d8b331d1600d41138f25047a07c40fc95d9150e255c1c68cf10bf900d60148cef234e0aac20482a505963a2c5998bbb055a38748fd913b017e085c4eb95b31cb245ec7118d6906aa205c088402980521d3c01a40df8ee218aa01ac59d006a00a406f83330cf6121447f84e70cde01aca92958b2a92085c23285130e5e067a01ac0290eae037c95b92df0666125c2ce85a30cf623fc242896724fe17c404392bb1dca554c76b8ee30a82098c4b488ed11e244bc4388035044e528469e8add22a500d6772849703fe10b41048ebd0336053c0b389351d5a03bc232804d1d463b8401a8ed08b3b00a4847833381be028c014874f06650fce7d181371dcd0cce014875709ce19bc33d8fc91b7236dc8b885fd1bc63b9a0cfc7550c26269c3c886f31385037e06f84092bf200a433d819f0666521c527822708125284078915306830f0cb3491168667121447f866f081257e42168217138e25ec3aa89a7066617645fb874f0b7d0cce0ef848511fe156c88286ad0dd60b3e04b821388ca13720cfc0290e9e037c014866f081257e433d819f290e54841a083c32a42585c995866f15c2089ca5080f122a616d400388e4833f00a43ab8fc901be1024afc867b03be085c09489c7033e50b46ac853d0426486c247931a8427342c273866f081219ec8b885fd25c2224c16194d1013a3c420cfc21723c619bc28f819f28ca1bcc90d419f89ce19bc5709171081257e4167907281bf00a43a780df0cf600a41998ae1044e1954a5080f11875037e33d80290666423c273866f081257e43ab81df085a085c10989c7033e069468580df29a20b0c1f9874f22e23564970853d11250cce337842f22b20b3e3aa89a681b735e46d48f9f17a9034e60e88311841010e1678ce28053036c01480430b3a036c0698add050219ec0148227008650b431480ff0cb21d341b18ab71962311c29b8333090a1c34290843d04850cce33083631a1626ac34083331276064c880924a8cb32a146f38d310cae410c3b685208c53010c6208043285a2a146f38d3120861d4c3e283ec8b3b028ca9294b881a7167406d8029017e010ca16866f090a18a43a68363297254c43d0922721ee33a4b17932b18c2188c38c806b00e64f9c4d9852101a614dc62346298b3a036c33d8029044e010ca168409150a379c69890430ea618a4995958b27ce2aac03a807327da293c9544629808652e42cec0db0cf600a4021942d081219bc2ce862926561e8436094a30e4e2aac37786ed00e65192314d32b01461ca45428c6127ce4fb22cec0db008650b462080a3166632f206dc67b0052089c20480db04b70f0cb3486a481b7010c06d8a3904b50b3e4178ce084b7036c20495f90cf600a411380bf008650b412d94870cde293c60388070cae410c62a95af1365096e06d8043297104062ed93e31305036e01480db081257e4a4380ff008650b433d8227059e1d3465890b30f421c54351880b0ab2040428b96470bb61672080ccb1017e568c4c1859c81b700a4021942d0cf6089c167874d156e1024afc90b301b657540408661051610243d082b704b60abc220904b07ca497417b809d03e201c408040db81b60b3a199ce7b2cbe37fa06dc0430cf600a411384092bf21e8483595290e2a1a8c06d82f505de0cca1c6c599130642a2199c527092244e401382b9087a5762167c043285a1024afc90b30cf600a411380bf071a201c82182cf290e4cacb0b95210cde4e3c1a0843d06aa0bcc17785b4859f19ec0218029044e0ccc65a82ce871b2d6c6588d590bd639ec96f433380861024afc90b32a52359c3a982f50a4e123c89c8a2a859f4c7c04e4029817e010ca1684090ce610b422082cf0cb20824014838d06662b743a694330c520d8c62385371c91311e043861d1a4a554c665438d8052196410482cf081210b42208673017e010ca16867b0146311c1c690b31c931d34840852106c50e3633d8659041219cc01482cf081210b422080bf008654443d086c1071a58ac393462980d63d2c2d086290f410cce204842d088254443d0947f0d821c4c1c683330d4500a61678409085a11040218029056e1e82014c2170cf610244e395f90cb20824167842d0ce6010ca168a3921661d349a68d0b11260b0c20489c72bf202fc8878a390516110416c87a105661c5474582f720961a8c8fb83872b661e8c405802906aa0fdcada92510ba6493c2b08f951dfa) (ReplayFast.packedGroup 6 0x89a184c4250cbe200410d858314e62dbc20681d715a2302c0b68c070a5e3004242874d17ce0b148b3840110f643fc1eb898d116e104456e87cb17fe48bc67480ff0eca0c241bd881e88232f9c1628c0b081a2dbc5fa818708222ffcafc8c4717b12b4649b874d17ea2f9ca3583fd019e220445994108b07086c212865f0b9e10342c18ad1177e179c61d852f175612143a68c6b15ba2e84a71888f132a1f2c3098ce90eca1de43b9881f062e1f743a2940504611f2e3e5881698d72e245df840d1732061c0b79671174257e45be8c47a8362b6611c8fba95a3201c33785530c9e205c39c87450f8608d405f894b091e2b643d085f10dda2eac2978ad08b07197c33d8583188e30ec297874d18aa459c43d91010cb2538c2fe8d4d1a3a05b4630cadd030e3f4a62ac40d191e320c0b684850cb221cc43d8919239e225463d84f915ba15c464087b70326205c0e681cf245e33a43cf808107660ee479382bf184d311e32f8de30cb221ec8b3874d16b930ee32f867b0d0224ec32c8cf88b071034403866f084a197c2a989370e9a193c40b87390e8a1f0c11a8583017e252c2478ad901fe1e842f882070dda2224568886b0a5e459c8e78c728b9f197c417881917a6173c4c18d87187605b429781110cb221cc43d891922ce473c44a8ca51a2a02e427c8add0ae234fc3db8193039e0ecc1dc91a506c5173e4178bd30cde197c40c855318aa30ec2978111090a17c45278659188e173a62ac5530cde197c41788190bb6342c7c48971090a1964623c18d0fba21ecaef91cf111e34544ca8add103e1d94a278ce90f4254bc87b914b0e2610cc12c9462987725b46ff8add032634fa603c4df0e9a2f9a5f5cd792346348a5c6c22117692e2e10d8c0896ff1c7c67e4b659dba2f525aec5e7191d2cce0658b6495db1d2406f4a5987860e0a129d0ad14b23e8203fc14d00fe038a0c0c7cf0302094a571cb8d22ce31aa56cd05d1296123c93487a08893201c4e2859d09ca4b1428092d50891167640389c509de193c0ee8125091e124411a859c95a3108c6634aab8a5e14d46ad4aa98c9e154c4b8873913be2a640c54aa795da459c58c48d797ca459c5b6400991ae00220eac1d50192032c5bf41d583aa2b8a532cb8b15e2033c58e44678c9e119a052ca67245e12144d38117023619c48cd91a3085e209c37987e71e4e2a1c8cb8a670c3210342c28149028e299405283c494cb201c1ab8d35069e5852515c5e7199e2efc7df8c8e81e310540784a0d8aa63152505cde714dd0f4e2f883d2845f1b34117439d800e0e721bac7dd06e91426311850884c716fc13149c583ba568a4d3c9a728390d861fe901e86a70d841a9446983be11a2197c80f065d15d621485749387202c8e448878842221a014c13100510e6e1cd920693471e4c5324815806a20522b5c4c90ad5267e2648fc292d301ac6f549578596387249acdfd1f8124ae155906088bf1aec22f49158d6e282a284c6150a11224e2f19272876b0ee41da4887832e450a090c437024121c62008f9290db10344364841883227122c1c7c30f92160a29dcd490a7635d23c3c0b505ad1dc60c68a4e8edb1ce431583170c261d1430b8a052809196621386588e1b05acb3246ab8cde3892352c7390e8a1d34821866f02fe175c420424384860ec232cc4850cde44044c68207040a03fc0c694b925ba1d94a8085d88b6b48bc2da462b88260c5c40b46299a7a3fb46c245b58cde1214a5c92dd13be17622cec2db1345160e4a583ec8ae712149bc892a89bf18cc0678ad0882310040eb832514190e7e2f58a27071b18cc43288691202250428086070d010d6e0ba89fa86b30974026804913f50cce01f8c94850319bc83e93d284e744e48a887790a4d098e9098a2284b7011415e4249834e1fc42b9414f8cde44e40a7964683371bbc2e74035806a066c124874d15b5092676e819a84870a043378c75263a0e542ec420390622d620edc04508ed066e01a819b033f2d644188b60833700d45b98167885e19bc41387e70fda2a1a0a7d13929d5049640695be8203102412d89c681d72d7429a8b44806b00a405f84090856469c0758035059604043a4869b122904060769381078903ae2048029234e10ac33d803501d6089c4cf8e5f05960a941398bbb047a576435140eb805253b401ac029234e0b2c204867b006a03ac080822701e352840789178820300a48f880eb806a00a48d3842b0596102433d94d101d604b411394a101e22eec00391630d6103ae1e18409059653443aa842b23f633bc95a86f72bb21cbc118409fa4c6417a01ac409005210ac8d380350256027c0b3812d024a44ec05f867b044e066c95b8087029e04041e28db908120b2c7d5842b07ee0e3c07580e7227e26da0a7cde7029d066e11391a708560b2c4038657208627e40758aa682cf0b2c8a08bea820304ac092866f234e10ac1658409048654ec17b84110d6207e4429855b0be24c12075c22701d608f469d83310789027e0148035025a469c204867b044e0e7c04f82b105562eec07381f90d56379c730409f805202fc89d8035081257e48d383c3085604b433d8227073e027c16586b12bb2443c07f866f1bce32c45ad866102ce121408080e72ae625c42ec85db031a1a04443820282cf00a489d8de7017e00d420495f9234e0f0c096867b044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44041038205234203fc0c68d410b6a2ce42b9963c941b29cc211840d141a24dc56e8c511a82064c6ff85351b4d28362118661141a345c8e7887b2202081c10280ff031a16d459c85db1f1258f22dac5b5155521160198845155319c48cd874501bd211610d8029184200a45398661006600a44228aa915ba11166a08445194d2aa63308aa915da31f42228cec95db19848e7887b15a74404564d1a11a812aa668b840d2bf2473c44088b307fa319c6538239058a033c16f48458e9a00ce0198845110735dc4198d74908b00cc0148edd1af11aae8b380cf2b29154620187ff22ce033c43d88812aa2234c45993c484870634b3240338066090c1c2c21b16b50ae66528833193d090e014803302ca19c421788270fba468c12182b9080e198469f91a10326222c22088cd07660f0c1c28261256d0ae62038661106634f48d081931116110446683b307860e141308c5e8487198412182659a2a110c69f42438cc220cc69e84431a2505966d388331b5100ce019807f9dba01fa0a7c21b17cd01fe10d8ab6806700a4019807f04423b74060c6611a8211145ea407fa3462b741108d1717aa0fec1904033805201fc12180c1006608840a786712b25053e3308bd51a824684444886b1b523a146c44033844200ca060c4070cc2320465391a1032619c421788272a56222c3ee83b3078623341c28261184d00ce5b28edd084635040c989c5022217c433091a1220224ec44588cd111221ac2a984071b521014b328de102c600cc0b280c104ca1a040e38e53029e1f741c2826106c609141e18099057109963ff8ad30be226042a985610cc207640ff85a309ea204c46c8a4f1ca61edc3d387dd0b3615449178845256609941b583b30709090e03f86ab1a2e090c4c1888314e708845ea48838cc205acb388d408487088412146ab8cc219c421788270d561f74640844318f5090e5ea82431a2d1aae3388aed233501fe211866123462b741108bd51a2e090c8e7816b1306061c43d887f1672473488088770a5e081c102811101fe063424286ab194e10a420484410766074c040839700fd090e2118661239e21ec8808205031a293cb1e81110a5e2ce2014c8310052090c6ba458388023c7a1a0c5e71d05090e1a08243006a00a45a18c8b058a160c4418c09042e289e4388bb49107348c162842503b21c0c0838889111a21ac09f88bb28aa33ec9118c2f176a05fc3b28c491aca179c51c90b31cf5160e64582c5081a201c21288010852289c60481df0ce6085c72b8bb501fe1004441898f064614f41fb8d49090a160a513c42919160b1420684251002076438181071112223443588bb28aa0c045da825f03ba195c82187390e8a289c33b87f30c55289e645880719f60a049ce84ef06464e12441c1d711065152121c029106235d41a080290cbe19ec513867f04861d346458d65043630241108bb5089e05b443d91010cb2538c2fe8c611a45090e10d8c0903b21034212865f1002154c49b874d0c9e33ec1108c8b102e0fec5da82c50e7205aca3582352ce221ec691910111a610a4afc87f32bbe0c8c220818d0485289e01483410436302432f8a271aca179c61d4a2784363024206893719f608845da8e7d1672352446ec5db15510d064178d77005300a41a0803511ba085c4188819033e327c5688bce8b3b20c440c819f18be282c64f8bcf0b3a48da46ec029068200d44188819033e327c79b8c1c8c1320c44178da48b3b4a1443243418b3a00a42128831105e20646d2840d043657e460e8d3d29c6064c444886b138a355c04c86091b0a23748b391cf112a327c68980b9068118262a9864f0be225c440b8f2d0c1127162978ffe8b3b00a4212865f106220bc6d28c5f0b3a355c10d8c1d11ba197c32c887310f6473c689893715ba361469e85e702da064c1dc81ce8b3b167446ec221179d167629785eb1672344c49b821b15ba18a460e44518bd6114451342a18bce2ce2099c3b909f900a601482170052109432f85a302661d3411082a10bae16743e58be718fe14dc065838d028602041cf8a57246e1214a3d8bd88f9714dc79b8b5d1cf516763a287392086195c3a6840b03ba2c046e3859d0c561f2c6ff86a527c91f2e0c68193166210a41de87f3259116765a482810fae2cb4277816f05ae59c47d58b3085431ce43a688070cde05fc2ce89c5088e13943bc82a10a6e1f2c5f38bf5058a032c1fd88dc8f9714dc79b89ab1cf6309c184c5eb1472320a150c55316022cb40d292c50be24f9466341a58fba1fcc2218b30826720bc09987cb04422b2209fc42510024f32099c221102900a6184802906f604c407c85370cbe29cc0d282a116fe2efc2f38681128221a40a18133027d2dfe29b9297191e2b46162887085431034403842d03be24dc327907d0822205c09284e507ee08d4280848f120224f434085db05420bf496241a5885a00a41bd8537105e20645e98ca5058a459c200960d110203fc43488b3269e395c513945902860b7c0d2811106c6020411b8b7f297129ce09893608f97307c79b8ca486f7032c0648b888613109432f8819100219ec1848adb006a2c6c5778807081a0b148b3840103ae21ac87f83d7127a0c8c1bd8b0103be10b433983f70822371c34093e5090a160c29385250ee61e1a2c1d19721ee4b32208c64f20fa04943c3437b83fe) (q (ReplayFast.packedGroup 6 0x48dc431886908a244044a081110d021dc45398d168ee3260c3b895de8dff329c4178ca4834b02940cf8029014a0694014867b15b61034113954120861ce43db93e5153208d437f83170b9d1bfe56d840d2a820ecc01a8b1b0cc20f0456e8b61161e2cb45a4865907f608e40b788bf06950696319803515b62c6c39c840d2a8219845b08427180e2cc40c98dff1b8e58a449b844717462cb41e2877b0e2a069437f4c07806a533456e8b0f28362cb45f5c2392095220e82186c911064e5a5edc42b088e2e8c3bd87f307620c6c0c68e0c974724dc223827d04ea0f1257acadf019e2bd25c6c2ab01452a663bd8a9896ff2aac0144b5d84fe0c6a564c657106e18aa450d167193d029611080a486832f6411c8be6845319841a041a3823e5722052c029014a068c114913b184108a640c80d283473dfc55b840d2a82047c3c08bdb04520c6a052cac9005202940d181d522762f520d1c6331efe2f4c0d18beb1746064c20f89c516fd068e2069541034622841e18bda914318cc2138ba1032627145d585cf878a0a8638f9336834753345ed40a5959200a42e780a503460a843308029114244ec22248b9993e137c6c248a1881a468c56e95f91a2e329c4508c66854300a40d186610c6622e41508b8d16ba46840b389372202369c628893b0a6a1a02150c66128d621ec88091a11a8234f433888f90a6a0a846944b5d8c66345c6898ceb0ce223e429a8193083e4c0c68148b9859610ac20684410766468c56e80110232051c45c82f713f208dc1918c3e834710ac2068441076618cc4188c071a7a533456e8b5d18be344c5d48c9f07fa05ac440887f019e08e445988c30345301ea7181931112222c4358877239e344c49b8d850bce56725aecadd0022344c07f93dd28d50296052913b02c9173e33086331efe173c5ae840d0e9a55041d98b2097d71034afc8bdb823e2eb2590c40d088a329c5908add2bf2100406788811a2e319c4598239006630fa5aecf7f1b51173e33086330b9e1d345ed8c07126e2d74297867f18aa459c43d910123422faa5aec4270cc218cc2da916709be21ecaa68d288b6b2d742da4c078cc218cc5d4887b220246846758c070a5e2faa603c6612202468473e8beb8cb234725edc74d0c66533456e8ba910f644046d780ff175b1e046204ba9a39e459c63d45cf884e18cc2e74127824e1d4c05f91112702038c08c910c971b059c6a04b7f96fe2eb25c5d1cf22ce2f6a5bfc11f0f0252e2590cadd239e459c63e4aed8326107c3864ae387ba5112564c02922762b24407882f02c92b260148f7f101e00a44178bd5156e198435584451557047c3c09451188128ae3308681167224ec68b910115ba2b22513c3bd2b011aae21582cb2889181e1658bbb017e44fc00389b486771074130833a83ab20c45e740a590623692014c02919921aac33880290c662aac53388f90cae2b8c052803503aa289c5c88607199d289e29a85371641029601486ab1556299c32b867111f2468c0b380a51456289c10d8bee944f18cc3308a270d0102965718aab0d5600a42978535014a3302571cedd0d552aae35580291dba4b7a513c93b127a440443591a115c51406280816f2ab51aae0148cc90c6600a450e80430d5600d42068ce3164631c432f85370196289c5c8821720862fbc3db8427155632bc49b8ccf0bce37fc1c68193246e32ecafc8c2a9557109c065853707f629cc61595f91976538c0c98325076e22244468dff118221a47a8834894e7032c91b94a50dbd289e29b840d22ce137c440887f199e21a446189370c9e48dc657881718561edcafc83611975287666f883119c51aae014821b0442010c2068ce317222fbc3a68c71019e459c200887b110221fc88088b31186538c65d84292bf22b742208c2b195e0ecc11c816b03470d14019c3d505cd00a6014862f0066103440b86c9253a068c01a857303ba1aac441c1250eb91aae01481a30d5615cc10b8033081a18bc40b929d0f861b2433e87cb8c6617fc60489ab192e2874044894b14723522355c633168515ce31986371769068e01486330c6e2e32019ccb1005300cc01a802903462d0c1cf8a670cae322c1628a26873f3b7444141a3806600d40148671233615cc35588f914ce195c5398edd15a21f2c2178a2b134e1e0c06585370ce22f3c5b7839f071a2eac6ee8143246e121407f808116fa296c38e81a294e7299c32b867111f200d4506cc8f1712211629b80c90c0f4a5c44a86071102241428046ab806600a476e80350ebd15ce2b98a670cae1aac7df8aee8d5700d458d45739dba2dca014c0291af200a401985730d563cdc42282171841211601480330d562f5456885728d5700a40198b608ae700d4653453b9952268c651414f88021aaa019c0290066053c2b98aa917d610745c5867111f2064c2e68dff014a14ea2b9c0291af2053e019857314ce195c422814f04362dba0a7c8450ae600cc7df8167029d21162b986710066299c32b91a311f221142118a0d14e614bc29a80a5175129ce5d08fed177d28362b984230cc221140198a0d0a5e14d453391a302ce327c8b3887b2202081c07f91a1245e346a506ca670cae19c447c81670846468c7df8a2b0b6b272c6404573805215cc10d8c208ae72114019802914e6283420685731a2e2b7433084448ae7108c33091cf10f6) (ReplayFast.packedGroup 6 0x1ce43a28ace944f5714b304a15926e2f7a45ec9e3232e0b5c45e8a5a941b02044e5c3c327fd2716204819d077a38e24b6c409033a0ef494f495f95d2459c58a48dd832e065457c424f880e06bc353832b077a57e4af4419d848a2024207914f059a10d419581df2962094412786a9033a4b0c6cb8a5a9173102416580bf10551a960eb854f279e22540b686a491072dbc8e78bf490c71bdc9c5486197aa473c68b485d974218246944841832e02923c5c409138e319a3b8cbd50192050a352c56d079a2c1a314c16f11251836226867700f206b2304c91b10d6178c319854f02da2254a3384f789ee15b22e7c0e704fa2a1a2dac5e310b9167668c8a2719c909ae610889d17fe1f8481b41258236023c0a640a5810e0ee40e8402980520294092913b1af1049609280a5034320c46ba4125824a00a47bf80a51af104960d0840b024a00a4052826b0b3a20bcaa08b43216635dc35285ce8b3b09ac01a81a1005202944178c8b15ba41ec6bb8b4319f63124a0d8239010e1e046208ed102560ccc04d426b8442068605281a100523dfc6bc41a1805206844eb8781228e57343d083dd231a55020d0c65f024a00a4052936116fe19f433f882f18122ed46bb8d23081a1d348d081932a82322c44483b3080221acb3a810f02ff24dc6b2412580523dfc0528d79034200d401480a50cbe20bc6bb840d2a8205fc10b8125176a359487c929682ff00a4052882f1aee1034aa081a11686197c01a867b044e302482184270e721d142ce929d174608d40bf877b20f60c6c62480ff04d51676052882f1aee19ec0d08029044e1d1439c8c09084e410c2069541006a1674691817f032617346ff459d814a20bc6bb867b0342089c3a2803519162b7483d8cfb06b22fac62441a180523dfc052821b1af208842b9865f105e35dc604874d084e322c0d08d232342064c4448dff10d6173449b810e83431d3456e94cd19f63124a0d8bea82ff05fc1e283590a01043e5da91cf19f502960878537014a086c53780a5043606840874467843614dc56d410f8052029410b913b043600d408781df0c66067c0b284670b3a2f544228d888b3b197c41888b903a9119e206907d09da20dc4e8410f814a00a44eb818d24de1e040968467006a3dfc3c9843703fe0be433d8217228e573407c83dd08820ecc2ce8a652c7a16d409285fd1ef63c8c347895f10c2043c5c694f68b6b58f437f8bd515b604448b393bb2c49167632f8029014a57344eb8437228e0f7422083b3042e06349378467006a3dfc319859d024a378c29d8681127a24fc435887722ce07445778089175516764178c431a164e2c1e1896c8a7718cc5068b1a88cf086c05241a18a6e0294014926f27c904960ef864f024a2e8cae640a5814a00a433d81a108ce19c421c8f7f142a209c5ad87850f16210411344678342034c01481a1014a00d4228c67b156e2b841138be71602308482187b70e721d1420695410766195c403842b0c6620042248bd92bf20f0c5ff8bf506b2108419283fb0a0231fc60587d702de007c161860c8893032c29b923714e60e345fa893718fd0686014913b03410c261e19540834b19ec650853a8343068401481a5014a00d433d8165081a11241849541078602fc113865711050c2601a826502ca14dc33083091a824684446886908a10c2629b80350c66109c418859d0c5205fc184444982ca1034afc826502ca201c29b936103ba410c364875d05a615d41848d1714e6319a184c5371062344c5398c5e84cb329c4188c9e82cb18240b241a1834a00a405f85370cc2029401a86330cf6099420682272a82410c3a2873906120684224846707860d642808c510d022b4c49d4501885608d45d1877b0e2a0af418d831900d6490416882db13f5119e06585370cc218cc1e2893718a21a041c6893b246e440461c4449819619ec11387390e8a410c2069541100e10ac29b907b136a0fac2248c51071a114691b8c6688930ecc2158661046a2e8c5ed877b0fe60ec4445818d10ee39445fd41a1834a00a405280bf04ca0c24065867b044e410c3db87390e8a1034aa08537006a109c0d0844907860d6422887d72b5e156423385db12e2378a233c6610c661a046ff893d0326240448d8d290a0233aa228c23517461dec38a82bd0636020407f89f0889314dc31983c5126e0d7c4fd95e52c6e06cc0d584492502272c61b4449819614dc04392371d5a008c1c641a1884e032c33d822720861edc39c8745081a55041d98807085614dc330863320f60ef44da83eb05a206842248c332502313c0b78681281624f2224c0cb0a6e48dc539838d0bce340a0d0c67b044e10ac29b86610c6608d45d18bdb0ef61fcc446831b076221a40c68073034248dc4e282db158e119c61e4309806a329c33d82270e72410c20695410a6e00d43198427089232042da8193126e08d46ff83c50ef60c22224c67b044e1ce43a29043081a5504403842b0a6e198401a863320f60ef44da8c2718f60fac52e8c8f046a2e8c5ed87f3076222240c689011bfe237422442658052069429b8661014a00d431986ff26c2102caa0845104ca35048d08193083e22346ff88691a1648dc150836284cb14dc3308633105e109c69f91a1032622346ff88690bb6342c4c192370aa60d8c1e18a6b04c9114606585370cc218cc83d83bd06c6))) (q (ReplayFast.packedGroup 6 0x22e443d887f220221dc72185b5084605ac89d8cac917306542f1842f0c66473c33a913b11f2209c6568d010f771f7421195448023004411341418c661eec29a814090bb276453141418cc22f140a08d2f14c6107c0c988891bfe21ac55d8937138105065e28585077a342459c814115751eee2c29377178619841d9842f0cea44ec47c882719a235f4211816d1da6064c3dd8d2e840700cc0758203005221744e948918c661a0449e886b1672459c63c485d85722d6c20d853522764b7c2118e43111221ac8b38bce883706542f18633083637fa297d1a11c86108c65c4203881200a44e9842f101218cc5ad8195040614d422083b30a5e222444588cd0c120f0c56e92b71a7a19d489d882719be1f7427e460990d62f3c8e78d128a5f390c20dc42304f744ec96f420396b606542f1865d0c6637fc34083c70846107c49d893d25be440443591a723d603fc45c91d128ee2e82075c0330a5e080c13d841b0a6e03aa20dc02902ca0c7c82186c90eba153460986330d0224ec88080d31c8647ac20d842301fe211c50e427b806614bc014831f0a9a18cc42e82211415080e01981650a5e00a42a68c130c660c7c13d8537040603ae11080ea84070884101427b90ba1a0449d910101a6201c72191eb2342108c07f8d4104f62872297c029006605942a68c130a5e2a9444885351b4e034c29a8608912318cc4488681127a21ac5ea916704c92246319885d81a61dfe0ca84271bfd14be01980d3005200cc0b2854d0a5e00a40b28535154a18246d3465f82d64e0a304c3c91112109c3198bcf0c12598c307cd85126e344a2a6c5e3154914be6098aa501a618cc0ca86811bfe24ec49e83c70846109c20f910110d647ac07f8d4117aa28745c08011033d0c8620283208a0328c43bb8d2713a2185c076916518da0b5a019cedd0065119e2c2840d0e7251043bf8ae50c220f140c584518e2a1e82222ccaf239e2e421c6c781158d0c7e110826c818324740eb831e806700cc10b854d0066111401480c1083208841c6826c88931ce482184190a0255021c6c5e30c66329c6108b61032a14dc73d80cb1bfe0e34671841f246e55046a083c118cd11162a680330052304c06090430f6e1d1420c8633044209b42f18445126e1f1423385370d0224ec49e91011202246c1e48be708a2302c224906917b2295c4a58a3888cf178c400863316022d240ec8195084e0f242a78dff11122244307891b27f911162f180291826030431984450a6e1a0449d910111920f245f38bf50892221c5ec95f917fd11162f1863316022cb40ca8427079237fc44493e5123655c41a08b48806700cc014854d088a365410d865d0bc618cc6538bd516c2459c29b946e888b00cc014854d018211142f18029018219ec10d80f908ce24dc2fb853b04d63d7a233c029018210342f1865f08ce178c32f863317122bbc5cc85370d0224ec49e8941119221ac4348887246e2e84afc8c5688cf03e401480c10c6619ec5d490f910d624f4340853727ca2cb41a0816b0bee061c79744458cbe324c5e2840d043610048b38b51110221fc29b892910d2230c91b8d7f18a6193c49b95f9102e342469787b706c100ce014854d0182119c01980c1182611145ea4341881a0d02222c633081a30842228b21085244f2019c029006509ae0658bf08067178c60980c10cf600cc49b8add0bee093c44e87f904d640dc1e487e110ba2222019c40d0bc618cc51586810a5e00cc5b78b9917560f244458877119a221c5d0842908820ecc2da816f177e0d0632788170e8a1ce43e18a9d046900ce2068633175221ec4409101119222cc1e48be717ea1004067888717fe10a4afc844106820ecc0194a2b927624f4880886b0792220a233cd95081a18cc6498c11178a459c067887b1102440445994e31a5e57e462984290802103456e84411a120ecc11c8033806657ea060c6ff0b5a178c060865d042e119a4f0cbd3105e2f52233c63313c2119c5ea49e18c6620bc5e98467a2ce21ac49e84670d01030637f85ad182603042058ab7032a178c31989e104422b6c29b80cb0d0237fc4a0841f10d23504a2c95f906c527860ca85e30c66109c51540c1956e27845378add018129be41783c92a1e2f4a4f0c5e30c6627845ea80c11a2e473c0b584291cf22ce443f80430a6e21dc56d85b5288a0ecc535c3dd08812786417842717a6598c68a45ad93c216b2355c7bd2ae115362a6874d0d55279e49e891b10d624ec8e786a51a051aae3198029043627f456d82170cba178c29b8681127a21ac06d85e30cba2b6c340893f10ee19ec4178d6115ba040469f884106c515363a680290a9916761db8ad48a9b304c3198ab70a9a16b42f1859d17a629cc2a6859d17a62adc53585ac8b3b2adc2a685ad032a178c60986330b3a14dc56d86ab156e16b40ca80431cf2345456e81af0ff236a44f38d3e8b3b37fc59c8423084e107c2ce8d428a9b2adc609863313c220bc2f1854d16ca29bc539c42b059608843c0831d15b603fc29b8ab10d0129be6098ab713c220bc2a68b6514d706542f186330086108c515cdff0a6e088456d454d93c220bc2f18633145614dc56d854d0d56338a2a6c633105e27842f18a2b0a5e044420287ff03b2108c73c8e431a2e222456e886b13021fe40f6874909ea204c46c87b70a9a501454e86a294bb) (q (ReplayFast.packedGroup 6 0x209a39bd28707610d6636683588d7b4d9c4ea46a593521db2350d45722c113f69ed84fc8d33288c2ea4681880a1ef40f5911b281d0b3616694088cbf3efc66c4659835e4032317cac30a51187693e930e8c1f527436f4609858a15422e7c6450b3517363de8e548a03199c32c43378f8a185a13ac5950d9210343248807044a10ac16591a7017e27e400f822306a22a1c4db80e70b9e09d419b800f2b6647b226fc5f32989112628a88b48833435487784b51e250bce3a2874d0cae1ce420c81dd101210d426f8a5d0a0103060198bb50182178c0148033000a0e7c304810f0c3a112433c8a690c5e37dc07e86f311f2077c206842f101219ec69185f726ce57143fd81970f62183c1fb8cfb0eba271c16582f329fa548c83a8c48889319e447c84491ada173467d865d14162ce229ac5e3032a14d230ed3610c1300a41cf821b006619ec5da86371ada178c60481950c1206bc3078cfb126e17dc2f18c09032a4052307c53b1a45182601480331ada00141cf821b1812178c5da86370c122b7467d4609832a224429a457382664f6c19d454d877614d21cfc033073e001229dc3b70a6b197c8e742418d7a0902297c197032a2fe226fc7390c56068634981a088932024209914f01fa0ef46fb87370fde1aa418b86cd28c10f461e88b9302de2eba1e8c16b02da33d20d0c7771461043e76e8005806600146bc40eb8a82224a002c00500660682002c0331af2001410b8005021e1064075862f006600a46b685e30cfa4a7460488170e9a24dc1108cfb168606541e487c90f861f2c4458359199221dc2248a8b1891043e65880eb81d600cc6bc40eb800a00cc014867b01d6195c20c88170e72043c18f8937062e085c2f185d70bee3024110877f168614f46a48713090e1362087c005042e03ac0028657021e178c20c88170f6e00cc604822119f61dfc1e48b430a7a22246a4891b2ae20d046b2410f800a00a418f40eb806603aa002c5730182043c002426b883621ea087c033021e35e20eac0870b05043e014867b006603ac49b85f7176a178c6b2816d15ba1fe469181970fc240dc7fe906d105100160608005006603ac5da821b081a35e42f1810f19f62d0c43d887f02d6232443b8601110e3124afc8d22800b030401987930ae603ac5da8c0903aa24dc6bc81950bc61dfc1e4888911163594435891b10ee21242a7816d112a381422781cd0ada04e400241d59af2109cb318cfa81d718746bc40c1805235b4019c011042e030429a8029002203ac0ea821b00660f4407c867911f219ec55d85f70a7609ac7b9441b924a444a060c029002203ac0ea821b00660f4407c867911f219ec9bb85f701822bbc29b8b871ee5030633d85f726ee106c32e80c10a6e14ec2008882818319743198b4716322a9c06784df10f621fc6f780c0883718cc5a888451af90f4610d8df70fba19e447c840d0c6619ec40a865d0bc60f4429a868112762504492886908362bbc5df8e33031a065c52d8ba101fe1a64afc8b7c88372504434893d123621ac49d840d13ce1a944e38b49189e0324a2c43d1979e19e447c863307a221146c243d184362d620eac0290066153400881d50c662a9413281410cba459c435893d0d0214dc10d819e83ab00a401980eb0a9a0044319821b102a19740ea853510621a0449e894110d621a4319867b033e21843c580870ee107562a681d4868721ec060887e83ab086c40a865d0c66067c29b8681127624f4435891b0282473c352860e828307545ea40eb8022085c00880330c6600a407581410a6a20cc1e883430cba178c340893d10d60ae48b38bd287a320cc29a86330cf6086c350865d0bc61a0449e893f10d621dc2f18409043618cc33d8bd316e6473c3ba8d1502c6271c4e292b7108234fa0a0c011006600a40a083430cba178c31982b9179e459c435893d0d0214dc10d8b728687086c4fe4141802200cc10d81410cf600a4008821b0d42178c32e86330d0224fc43b893d10d619ec014801104361a842f1840901d603f46fb86f3085a077c01986330c122dcc4e389e316f60fac16588411a7a0a143e989c5033a0ef41d386c3040746a476740eb80660592008c0eb002224b401980eb00222d6c101853704422dca101c02908360c7a0a0c53716e500460758033040600a4008814106862dbc29a863307a219742f18681127624f4435891b1716459c3528a1487a32f847df913b17d10d0e5b68be511ae4ebc2008881116644eca088bec828300a400886330cc205042f181950a5e14d43408dff127a24fc1e883c7083e21ac45788c110ee10343dd8ba1171257e45be858515ba0ecc5cc82e1039e0d0ca0947bb8c66459c5d493cf088914be0148011028206542f186610f7622e456e852f111221ac45048b9917222461d98584910718cc340893d10d622449e79167088b24dc6474141805200446498bc51f7e44ec66940118c660044608865d0bc6307429a8681127624f4435891b028224dc5b786a5181505062f186330cba1a0449e886b1105004633d8585076618cc33081410bc6065449485350d0237fc49d893d078e108c20f910110d647ac07f8011088a24dc5d096751a5111165d08b3919d500461de8011088924a633d8585028206542f183b30f7622e449b83bd0bee06bc80a47bb885e19d489d88f9104e2e443dd8bbc9173) (ReplayFast.packedGroup 6 0x2a448d188b12576179c318c6610c6220cc5e78a211a7918c65e98d3f02da19840c9913d1da50f4e2f38c51106236120d2c0b901d2596415c40358d8603ac0d280290e961b0c21186611dba00d41e98adb0222041c47e403580523b743a58adb00523b743a580350c6a18c46c340358cc24c3c44688bb006a041c01484230dfe260c911878b0eca23fc08841a5917a00d401484230cc223144ed930f020e069444682c511760c143b288ff1ab223f629e89f4918b00a433d8227117a108c33088c5033e410c98781070e7e0c5c44688bb24461d94273848f2a5d22f60148671152200d4211866116e60ae4a16930f020e0b14a0f487181d621c4014874b01d63b7455b487190e22d6a458c809232121c6014865314ce034a3ddc2c528291e2e29e8e7a83d302ac01341718f161eea066c0cd02e207a241ec74b021d1b0e07586c3021e1d2c395cedd00851b0e361801119911b0e96f8821143919e63958e1081d703ac3618a1d0cf200cc66446798cf22a4496f46c39bea03ac002874b008503ae10d80ea8b071a7cb00428590663452075c0eb165a085c142867901d619ec0608df5152234544d18d12850b03ac142841b9a2e20c4689428581d62244135cd17105e3452101c2bb107a546a075c21b01d5067613593ce81d722c410b80eb1bea19e40608a9116e503ae10b8583116237d433c880903be03040ce8203138a25b40b188710f6e2a4440a8da501d6361a101c2031bea085c0608679152220542f1865d006a077c4ba80fd1bee1e243ee87fb13864aec69f8285032e106c43942859a7e361c0cb884102da07345068c648407085c060867915222f4a0cec8b11bea160c10b80c10cf22a4440a8035080e077c33d89a301fa37dc4e38bcf18be1e241428405117a0ef40ce89c50d86080c70848bd8bc634f43fd81970772270cb3a92ba90e316044b5424d849a4da22c1c8b11bea085c20386791012077c07e8df70f0623f41d983bd078622f401488e515222dcc15c92bb256e179c04388710b062f4a47ec8b1080e10ec220487185720b1433d89a310e22f3a2cbc5db0b2e4cd245ec6f30876077c45e48b19162001447e874b042e050247ec21713c1235e4549318918f1f8459848b1843622c2462c7570e960992458c8b1000922d63a788b4916322c43ab874b033e22fe5688264916322c456d48b9a11e0442458c8b1116b2b4437f48b18e9e05921e9c3d3149d22a63bc89c306cd0c3e060830f0009224e01f921c91231d2c0024845879e57ea3f7ca810abd1dde326912122891dc607f86908d4b1a943b6c76d201e10623b6c4ad097212ec78047539e2648f42538f068d4b596c788465f809e11ca2c2c07b0359119e5f187ef17e50ed604a808f004d059e4228d8c824f05548f2401b8436006a011cb6b00463ebc0df8eac8037119c00d8417100e059c16595810856049a0b3c4670cbe059c00d86a50e9a305c69b8c5919b236641da8da082cf006c35289370ea6105c2c2842f02ce1d3431094fd2a4642042fb845120ea3162352c417048a0f0c220959707ca1f1488b8a87029637449ff465f95ba119a310c6190c421db44d045738016060a233c01b0e9a0c1a228d48b1541006e2b9874b00350b9e227816d0c7a546200dcc99003624dc10d8add0442114460b82e71a6d114600d857308a21a946d044518036088456e821b126e305c5e4865f24fa1dc2173c2e717910d1640d905486830f6c88a401b80363262173c9ed0cbd006e1a285730e96103410d801b04420d0432788170f6e11441738b9717e633dca9e8d1085cf0b9c5e48361117e231c88090ff29c6459c60242e7979a0b9c893836088a3193c39c840d102e08d42c2877708a20f121a0c2210e96086c1a08da11792197c43d910129c6305a1a0c221030e086ca6c874b0b0a119c1d98aa9179230340d784010cbe0d0487f832519b20d1c162841d1c020f5a1a2c01b1a6d0d0667f8d07292239da173cbcd22ce35ca00dc57304361d2c110834114ba006c63b8be319122e1464e8641084e598c5558c908037297410d82210e96006c5cb8bf319ee34448b3842710f644047218aab1a0d006e206842908820b9c32788170d921ce43e18ba30d36006a173c89304720fec206842908820ecc110874b068e2f2432f888110fe22cc461834507aa0b9c0678d6e868315cc20695f928363264686840d085211041d982210e960fec44982391122193c40b87b7068205ac1a588c5118e22cc87f9167295a33121a0c739088e2e3c16282e111620d0456088a9174e1c045514891830e2242449c40d2bf23162448c34715b1218608f866f10c11b0e1de832b0d861c8c4cd86ed0ced15ce10d8c99182e22441838573044234dca71888910d624dc6c0844f179115ce2b98da091232b74183465f889e459c6b145739932305c1838891112610bc33888270fba50b43b28a91044244ec4d38a590ae6197c6b74573973e2e3c5bc81930ae5224e4108891085e19d4a0e88270f064d9c3ae4891860e0ef42c24883802e002ca86486189ce3d4c3168559136d21162f28d508fdf08e45eb47cb8c5a171c91447bb8cde3d4c13192288f631cfc3a88a55140a1f1447e478b8ce2194c40384e7229248a471f8ded092203847318a17140a15646168aca8eff505c91147719a6e497c6c646a98e7e1d44354476d93be)))) (q (q (ReplayFast.packedGroup 6 0x3b744f0407f844203043a5807e8bcf3b7413545cd8e96030229dc1970a7516ce2a785cc821f043c5ea45978e3e52a2208d1b12bed0fc61f8841089f714e443e44eb90664652249c41d0f75122e31e955c819b18e406644519576114221cc5db0ed910de3a7941a882718ec355440f8f3e29121f9cde329cd0f4e206954083431a740d042cd8d8632aa008c3390021035e06b82cc86ab10fc1aa43b5886226d21adc65113390d4633789b285d318448c042418cea33520abc1e102ad007e405801e807300e412042818e9641fa13fc7bd1aed093e273828083ab033c58941a58b26098c96e4161a2ee2fc208cca651689043e3f08ba0820302fc4be40e996662da45ee40e58f0254c206cd2c50dee54ba05bc6350c6e2f4a052c95f1679023e04781d50672004433d842b2b0202941cf90930181029620782cb0856560418480eb044e03a405f92ac811f023c087808f06720044052874b016e03647bf9441266a186c54c81010b2d03662f1874b0b5a342c20384372a8102de4c18f7f1575029606c80b7011e1d2c19c801108560c2456e8221291a0d8c18b80a515b5036633d808f03aa0ce4008830915ba068c11340b7811e1d2c0ea8339002229e455b40a58326298cad880a4811f023c1cf808f067200442098005016e0cac21c862124f62b2406040b7811e00140148339002203045648605144d023e19c8011011e02dc203842b0882178c2f385eb25763eb421b89d2816f24dc55d87b107a5023e0ea83390022023c05b8b5b080e10ac184844115ba4adc1d982d30326298c445887703a2022c7d640b7816e088405b8653011e24dc06c84e701c9036619c80110826194c047867b126e17f440b81d5016e10ac220835f04fe02fc3298751100e0ce44308010816f104c3298817011e19ec49b85fd03aa0ce4008822708560c242208add05d2028c1af80b7035e008a05bc67b044e194c40389af033e0fcc078408f83aa04640478e4d126e2d6c56e82d314c622244358909034a02565e7883317a5023e08c808f03aa0ce40088b5b2576101c215822115ba0d42047c11902c2025419c8011016e023c6e6814b076a02040ea84130ca6205c1ad842b08822b741d9835f0916093c06c80d30d322a92245c1d5067200443d8943701a606340e888732202298caef8d4082c3046411081d506720044203842b15ba05845ad92bb06a318c420f82d39a7a20cc69f41618672004433d81d50856101c2208653102e0d7c0b085f704ff093c0114161867200442d981198672004408c893709f5046633d81d5044e0ba432a8add06720044215840706120464aee92752b1653e400a82d32276124c31581648233101c19c80110856110432a867b09f6410c39f811906be18ac2fb89fb0a22532208cc65506720044215840708820c2482187510e7e0d7c31589fb0916144426e91bf11fd04560d7936a81b310ac20384410ca6205c53487510f8a0d441af835d0c36265c0b0827f01c202dc1da814d023229d401340b785a2045427580d9016d09fe08c827e8ed71004b3a45b3823e423a21bd5ab06be570a1f9c66f09ce3dda13fd3cb063609fc54d420d894a43a2078c3f3215103ae16580f081cb052c9fd80e501d5075619c8011086e083472d81d5126e086c18482170bc6001456d836315ba27843a783170dfe16cc42041d5841a043c19c8011041a396c3a7874b0436101c1849541042e0ecc0ea46bd8ef62d7232ec06f0135193638b871d0461083610b820c8303579c0c08d52841b0ce4008913b02ca030419c801113ae101c0ef88070ca6205c21b85a3126e0834ac24437886e193410d883d13f9193619c8011086e52dc01441d595b61bfc4f08171130607541b14437843610dc014826d018110de21b89fd0f1e2a9221bc4370672004427dd13b02c910de19c8011025a194c40386730672004421b81df09f656222d9d3bb128913ee27387ca86ef34cc2e84309880e0c22080c7c706cd03ae0228512806b0b447cc40339f0e3b1a008cadd00221b0c07580330846390c4458877111a22ec444886b032a178c2d1867b035e00d41cf84fb0ff20c5c3b58101044227841bb85fb20290dde31b81650e9e242473686fe8203108c33d8adb020e02941b183c302021bfc162830104be0dda27dcedd085e20241cf85a30066108c721888b109206542f1865d09f6193435e867509ce50743c48783104e1f749b385b313aa11e48c49378834b18dc0d246bd885e20241cf867b15c219d4273941d0f121e0c35e882689f710bc21192bb09f620ea01ac0eb0022168c0d78033032a178c33d8937006900ce0198ab71dba2d6a019c0330e9620840694033806630223b5c5a30d33065433d8abb006b17dc80a4011806a004408dc83d1dba16b2008c0eb023613c4008411b806a274c6b686530ed500d60148871006a088408d874b15ba3b744f083170d3218dc531888910d61e2c05c80e92cb21bfa3c5c64d0cde398c05f9191115258bc3dc87a08d332b74014874b044219844f081710e9e1bfc227887b2202468418bcd41105e34fa0b8cd87105e362208dc6c30846101c075878b023624dc0b2411b880e108c3c5802909ce19bc203867b02ca201c3298171102e38fc08d81170ea21cfc3e2831701c2009c24791452a5e11944ef80930bfa1a6433b92308f1719bc0148221085e) (q (ReplayFast.packedGroup 6 0xa403f8945125a2e6203fc00518f501560028011165900a601280050509009676e8891011e3b741358005805201fc069814100aa00a403f80d3028207740128165081a001432988170f6e1d5c13283fb0ea21cfc19c81ff0cc203acaa095f90766186c1928a630452064c2218889111a2304434834902c627ec05c8511022220c412793d0822300a403f81650022067c6d385411402050c6c490131abe020491a81ae81d70ce4014807f02ca00143ab80d302820d640ee840d0ca6205c13287510022067c542808704723b44199809b00d6093c08440d3805201fc0b2840d000a194c40b87b70022067ca35815310fe2a1446183612bf2186a012c02900fe05940028011033e28740888141004a015610b80d2804b00a403f8165081a00440cf8005022205040ee875704ca0b141fd8653102e1d4419c81ff03b24024083842301d6222444688af10d222ec17082e5058e0c04115823901721b8c54289fb02e204fc01287690c360c9c194842907821a4411d824f00aa48520b8c02900fe00440cf81650f6e194c19c8da7049e15045298aa51abe18a44848d8882a700a403f875704ca031c3078944822300a403f8757117d00a6014807f112104160638aac80871e0407f93ca8053041403f801102e204444fe80430052099c0a9404380fe004408888150dfe04140b88adb00860d8c11c898302de021c1dd860110f222ac1518701266d0446082807f02e204441b1827b04cf085c83d8ab704520c5a088c10500fe05c42ee801115b6010c002816f0c0221cc43a91011236104c1338da8820b01fc082874f0009041613d80430ca2004408289fd0aa60ae40144105820a168c13d840b008610ac220807f0672004437f80050bc61e0427387a10222242451c8e190b2e0f141b18ac7010e08e4aee8ed08223004433d81110bf614f404492db1e210ae651d878109ce1e843a3952f017e1ee497e427b80fe054c0024267879252dc55b41538086004433d94b7044d010e03f80430009046e0878bc4808701fc3a5874f0086046c0a9840b04ce1d2cafc821700fe004437f8ab7062e07642119009020e0c94444939d1bf2521c0c98e1e84cf054c10b811b0e9601fc37f8363156e0fec16282392012222445782e0840f590c80241538e96046c03f89e100861d2c03f88b4823701fc002874b020b01fc0088ada81d7402408384230efd025603681ac80ff01fc04a80c18f1e0c3a04ad13b00fe085c76e809500222dcc07e876525be030416980eb057214ec40a40eb883a0c941fe81d7128a031c162887b1102382445b88b30c16200c402922306060b7c07f8103020a08b41338a5b047606340a940c180fe085c76e809500222dcc6fb80fd0de61fa41cf8d6b15a20ae203fc07f125a00449b0407f885e3b740088b7316b601fc40a839f018219f429e8fad0cea44ec41392df0fba108c73c883b012a279495d40c180222dcc40a85e3073e198459c80952942058cb3882d320f64adc4d592df01d6469a03fcedd16b60ae413d801116e640240838423111a22eca8e922280230044047807f02360a1420d822101822a443388d08823701fc08d820702ca001420682210ca657e40a088170c360ff4a35816b0f6e0c941db95ee840f081c1c28a670ca600a21c2c11b040e086c20695f90442179c2f5885d0c21081e217822100fe173431080950ce20b4ca35882710f61f744648cd7070901fe04784371dba224476e8207002201fc2d642079dba18142a680110b5a00a411089e128d621ec45b910107fa075c3a780430dfe0b147048317085257e410d83c107b62adc3308423040a081c0c684e70cde03fc1d3852904be1d94181460590021ffc6d4454d8236023c21bcedd04d61d2c01480111a11046e08d84370a9a2a1400282210eae0eec0a082650c0a18dc738861a8a9b10dc110854c886f046c0b292b70b9a1884217867105a6209c3f687e70052088404a86371ce235ac15c411b907a046c110833900223b742d6836313c200a41dd946b02d61d3c21b887f0dfe21dc46182390a6a412c7de87b70cfe061cad581d30116044208dc33900220ecc08d83c50c0a2a148d18c528c0b18842068605000a08843ab86530282099440b83fd28d605ac11c87b72765181631091a3044217ac060946b02d61d5c329887f0c0a57f446187b70a6918860b291a30b99186e6a088311a7918460088d2e8c0b004464945eb80222f122f3c0111821173600889cd0022364a08dc3b30672046c01483c504421d2c3a784370436468c4f086ff06c62adc31b823928d605acafd8661209621ec43f83cf0cfe440443b820703a603fc04588b88237004408d45b58292042229ac3fb04720eec1a5407f8052047c51d4011844201fc00885b5028205942158637081a110410d83b3011e034c29a841a8b6b44ec008c07f044200442da8141083618dc2f388310b9a338a2f3c5b500fe08840a08011083618dc66f85cd9cf2086c06945b584421534008807f0442025496f82850c6e39e41c24285850a344a2a6c821018114ee16980950c6e178c29d40b787b6595a03fc2210b9a01fc11085e31dba278431b808f04d6473c0b5853b10f621fc18b910110ee086c55b819523d616d42a680ff07660d8caa083dd1c3901fe008822101821d2c2f3807f044203043a5872b044203043a580b71cf2) (ReplayFast.packedGroup 6 0x61c4bd85530c9e0fc40898350861f24b44a082e502d60ff4b078e5701fe255c20695f90c82032418780870c66251431849578c8203240b588150cea251616281ee92831d343f6493f803603aa49ec01b118124ee0a9892d843603aa494c8010ffe145a484c82d16b123f63c980d2853b364c52f8d86852f0a5c842828f20c90a5e14e8297207d236e46384a31e3521b602b937b10d921368259089109a3b6a463c753041a12e42508f0a841b12f425d820c8ea71d4c91e84bf0952438a436c4a50a891af635e8d69172a27fa41fc491091217e2417c5c1098a36aa410c5bd1d211dfe297819318051af66b486bd0962126478546bd9e02129486646ab9a2605bc5de46918aa6156c0c4467b8c923aa22eec4272cc51636333842714c208122c0c423107514f631b823902c914a611482e5842e18120f7c40103de0b9221cc14321f6079a1c9c53924a90b86273866b05c10cce2de855e85c347041318528859b1a4cad442358846041c3bf9294806708d401981c9038e3aaa11acebf204207147d841a194ca031c5dc4167832a065c5fe415784461ce40ab89fb20ce06820abc40b0cae1ce4403843d02ae058c40b87b704421d2c1d98217078a0bcc0d082d7001a06240b386290bba18d42f586330bc618c438180cb207506861e282f3087a102c32b88170d9208843a58807042e077400f83f70fae0c8c0b386290bba18d42f586330bc618c40ec84271002032c1fd942882cf102c32b87390e96205c1ac8807042e077411089d1078a06842148223059a08d499594932b164b344fd839310da0e3c474858d0b020e2caeb955f06a2059a166c80703ba1aac348867b105e10e40ec842704720fec162880105c25084456832322020fdc72183f104d908d61118359042e021c11a8333104226e416643339da23a9c0838266846b088c3a582170146231c0d987131f36041c11441b38666054c09895dd036627ec0c483590816195c93a958b01a6205c39c82350d7a18cc41082cd15ae16b221bc28b02a604c410b853d0cfa20fc199958b118e02ec1ac841d04723e4408384372b96034a41fc087017620fa463c3330cb920fe33e83591372107209fc0eb118e0c940c9841f076e468444588cd06fe097c44486570816034c05d88170e8a107c0ec83250ef6119c31b87c310020fec09f883f04560b0c21588da918f0c940c9841f076e468444588cd06fe097c2b0816f1d063334040808707e6093c06980bb0e3e0d6415e48c5876e0c943de911e82eb07740ba80b1069d23060a980ea917f147c3d048bd87b6537245cc4d5008a4b3a45ac665032a281a1a3c10708465154a449222800b00141a34167800a059a00dc005003522c60028abe915700145444891800a25da43ec005141121e60028e1290e300147eb40c3800a030a430c00528950c1e002830690bb0014a6c4841800a52f241ec005297520d6002956a90670014abb4831800a44ca417c005163d20860028c6e902b001466d4545800a1512402c0051b35200e0028ab28fdb00146cf47e9800a35c23f3c00517951f2e0028d6e8f77001459f47b1800a20d22a5c0050a95152600285488bdb00142f6478f800a32da3c5c0051a411e260028d368f07001469c477b800a36023b6c0051b051da60028c908ea300146c6473f800a362a395c0051b1d1bfe0028bf28d87001460a46ab800a2bfa352c00518ed1a660028cf68d2300145954681800a33fa33fc0051a1d19f60028d108cf7001458b4675800a326a330c00517c5194e0028c888c6f001464c4635800a30c2319c005185118c60028c248c5300145eb4621800a30d230dc00518b518460028bcc8c1f00145d9460b800a2e5a302c005179118060028aea8bd7001462e45e7800a31322f1c005188917760028b0c8a8700142a145cd800a2d522d6c0051989165e0028bc68a9b00146cc4541800a306229ec005183514ee0028d9c8a6f00146b94517800a368a233c0051b4110e60028b56886f001466e441d800a327220dc0051aa910660028b3688271004526437786ee1de4a6343a795de2cb45a48b430d022d7a1c2ce69053a36e21b1c4e1074e13721a4c3632c060e142048348874f17d49c34363a0f610241b1439f8156051450843858f02580a1b1c363004b1d2405f802486c7580c4ab8271023e02ac8fb8a11048e4cbc36082bc86930b2c9e343298fda532a193c69b15360c7218bc88f0cce261a187c641019204ea180c6c1265d0b8e405880d04610b4e1698b7101962dd2169c0c70192308a163c07109290ae68b591cb26f90a8e28b85bc850b1a9421c8285083212c486d4285897a588213dcedf211604e47ad426b826e3e72133c00508cd09960028d50847b1054521823d05ed093e0028c5884772e0c60f422b800a3362114c005182d02ee00280ba833f19ac316417b81960b8a05dc74d017505c60028d2a82cb00146864153800a05ea0a0c8c716c10446002958c81d700145a940d3800a02ea060c7ab0abd023e27392a080ff55fc0764055878239ca014c41503ba00a2012c2cb086203b434d802480531e04012c2cb086203b45d8911c80230b2c20480bf223100160478029002200940028bf50182106a008c025000a106c89d80550052001400886c300fe1d5c40a8cfb0a6e18cc2f18e7a80ff015400286c32012222443580250836))) (q (q (ReplayFast.packedGroup 6 0x36bca7180ff1a7e53344b28781086244a465280f92836041228bc7031dba36a220ec8b1083a088c5df441d9b0e107453e830f1162190c8e7887b22023b746c48529199e087c11d94e31b5e34a407f85168a533b746c488b1061e361c32191cf10f644043818528883b361c20e8bbf0c8614bc6c4830f1162087c2ee823a8a5f22c41878d870a5e088c3ea452f916244ac6678d870c860c3c458821f1cf208ea294c21f04750c3e458822317320c3c4588d151022340c0b893cf047621ec8808edd044a345c59683c929c636bc3818a7d19d603fc6578517a99a2eb2187cd151162344c0b8823b061e2cb420e8b99105a345c2828765085e19b42028d03279e2204434887b220218ec89d8caf0846041c1a388d514a654241008c7b14fa33cc161818d0812468c2f98485200e174220ec22311610c3e11288b082e3087c45841699a2636943de8d8481db054c0b240cb81da153406587830a82086c6fa85cd0a9a05a433f8325042e1f9c1fe816b03ae145c494842102e20f5c87f81e70eea031c3f4874f0ce905c62a681690cfe17340b894c1102905c628b842112520c9410b87e707fa05ac0b8830f03ce21ec464888702261caa187c0c910621fa20b8c1d7018e0b14ab74169843605c2065c93d0a9a1d34065413f8dfe085c30540cb819603b429440cb8036079411387890a9a24fc3a580cb0d4a194c746887b11923b74089841d110e1da2065c30f0802006c2a6874b03ca032c07c840d064a0edc0b581e710fe230c0b440ed8a9a03b43f688c10a5e199c40c81ff044e1e2409f81648a5f3b74233452d883e076446982c3271113f62178671285a209c3b287dd09fa0cea008c01123c113ae15b8728841b1d4c463820d11b63c22218c53b18c90f763bf852f1a3d0f56610882d183d0d2e1128010809b1a5c44d402585c6216a00cc4092961004610d82210b2e0044012834b01da013456e83dd0032181442e86430c6e093c23382290a7a109cafd966307aa1d442a887eb0fe60d9c3e540198032469a1eecadd02c90686275854c802300941a58add044200448d3824f0c0a059431b853d02d606848224011803601341cb8011044203b42c1860486972b74012832782ca0eec1274025abf20f748d74011809a10ac20482cb19de44740a386f3227e0044012932e83430a2c16c93b081db006c3f6404d844a006c02687ec803310fc21582cb01da006430340c38c92006a026c21b15ba030c0b284eb0a5a424443d91010452119c21395df1b5e063407f81a10a9a09f402683c1076614b43218add02ca05ac848887f1186093c1a581d7086203b431b853d0a6a57ec3db83d5197e154419387470f9503b613e84310596102405f80ed0d45165e56e8306818714b402680c30b07468c10d864307820ecc56e8165049e08a43a8853d108a598a1a5c52d009a08943bd8add101e22c43b181e5030e10141e083b3086205b470a8e171d0a10fc43f88c302ca093c7e3834b064646cc29e453b989e1ef4619452d844a09521e7c583247d0956110860481870b2c2048431017e03b4026880925de20ac4cb8147227d013656e8225003616b4026867f1a2620b497f867c809b16b4112801b043614b456e859727b22abc218804d100a030c36188710c864244afd887b06460f3c88083ab1c86063439f95df0fa214ea026c16b155e10c42f1804d04aa20b4412966b08390956977882d0bd5013612a804d049e0eec7e545e38c3619d41dd96328b2f16b4112852d0442165c2f192ef0c21178e1108225003620b43f345ad88622b8c220452d95ba1e042964537990e57dc0d6452d844a0c1a0cfc64709ce067a0d0c4310e6d032e06587bb019e1802065c0cb018e183a08cc2d903420462216c03709f212c409c937086c33d7c79481bb1e710b960b5816f177d0926689816b0d5508fe15e82c1072e352a11cc715047d069e3b181871652377c7f1413da17e430c24f8ef48227085c496893b02260d8472b81a701fe0b942168249149e04f411c80d2827b1014098813d11561a640448b81019214cc514413da1222204434813d08374f8420d413d81121f2c0648533027910b649d8165127614b21b0c1ff0a5214dc3e5830f022614dc3c4892d212221fc4618361076e4fbc216880f0b5a099449680d31bea24ec937822b116220cc2a98a4f0be206344b887dd12e516b60649091110221a42998089027a4bdc9154537925a034c187893b047214b60c38113101e22c43b180051fb11096098897b2a510fc63a38f5706cd08e633981df138622a498c848f06cd044e49682390fce044c1f8860e8473044c3e582390eae1fb211cc113125a08e406384248473044c4968239084b19d432983f18e96034a11cc92d11fa08e216fc16d0d0108e649683f101a624ec3a5867f296e10040eb816b03ce21ec44088b7116610b476e874b1252145c40a82c5084a234c16f8e0904721e0c30d8e57034e0f043b843f18802075c089893b1aea1fa434c816b03ce21ec44088b31bea14dc400840d0dbe178cafc878b064a0edc21088d3295e0b142d64113925a034c089830f92760592089c2e512820c3c3f684f1125a04c407c80c91eba14b4496813107fa2e0443f887702d610b4206811301fe04dc9a7818d03960d461d995988227201c278892d026203e4064893b03be10b42068f291e42) (ReplayFast.packedGroup 6 0x37f415c84c50a8e0a9436986fd14063b7c84681bf202107e61088131000e01446fe82b9098a151c15286d30dfa280c49a81f901e2071c0e48ead0a62143e0f8926b1362118492480f883f3084409881f88423001c0288dfd057213142a382a50da61bf45019529120e09ec108859109e715fc97e4211800e01446fe82b90da61bf45018131098a151c15289070a6208241089209230a0d4a0fcc00700a237f415c84c50a8e0a9436986fd140601f428780ab004e11dc8fb81f905b61742019c4f30065143e03e80510156009c0038dfd057213142a382a50da61bf4501850f0b8e174627980330b9b057497e45c781561b4c94d89c908c209149064119823232322d6c6850545165e45f83048b271bbc2c1c2a30929154644e8ebe8a7b01a4a4c453580663bdc0dd81bf1d5d14c68f381c9037a4052271c6fd0de20c1209ec13d00a90a1614284e300a914be0b6816f17320efc08d40c1a5fa0a8c2bc80c08a2f14c402a45058f363f520d2c1a5136e164a147ceeb051e41e227ecd8502da2f3a279c1b9038206f475b40c3818619244604307a0321e5480b43038d96471a0d0c383265d006e3c980d301d6006c3f681a1085e0c0c1278517080e3eda181c793060e0a2c217879301a603ac110821b080e2b7422082290c0a1e2420f819309e6500c11594fd04c238f480681af285a19c43b288270fba04cc46588cf10d622ec6f0830301720b0c95644f38f26034c075821b15ba18dc89d82290f12064c41e828b085e08aca7e826109fa1962270c22101d506863c980d301d6006c0d087ec89bb121426c43df8a862244486800107bd11c620695f882770794098874f0276089a1a8c6430c821d343f4413b88e20d4421480ed07fa05ac3e5864101923a3443f8877039606349a780ff02750d4620481e502620d42238c4092bf21156043824e886705045a8441b8e8e0d9c17195d087e7473c0b59502868f14f4127431d8f120edc0b2400587e617f43b18187116200147fd413d827a3bcc77884a52179022e0458054841b13841068054860b137435e805480ff1eb403f427d81a603aa132c45500a9080616d930c83db10040639455282217fc73588ac83cf0914acb40d9ab66582a02ac265083601546ae81e71aae0c1406c8d5f04ca07b4641821f180225946618a710e9e35220f6c305018e01546ae84050c86079c6ab80d91abe099433582011a92087c60081ed10f644046d7870301fe574c661420184ca11c427881e71aae0b6402a8d5d0c860c1406c8d5f28aa29c443d8cc3220210ac3c08daf0f4203fc36088470ec101561a38bab01b2357c1328305043e30040f38d570e9a320c3a58d4922ce21ec8808daf2bbe1c0ca7180ff031a330c68e878100aa09f20f3c30501b2357c13284331aba087c600822317560c743ab8c830802031c0f3887b22021c0c2798cc283cf079c44a816b040113ce13284331aba0c7410f8c0101b2357c89284e70c92201c6d795df0792538c07f818d1a9e3474a26805505ba30f218ec26504462eac06c8d5f060a10cc6ae821f1802199c2ca86c90f26352429c864109f6330c215827519061d744c7872f0e6603fc18e4471843e3002219c0d9105a357a182c30516750366132821f01b10d1e1118264860b0894132420199e624dc6a640d984ca300476a8505085e0894119822322761f743b286f3167635745d58cc3080a190c2118107068e10cc6418cf308120364444888d10d622ec9e783051a9a0b0c52f80bf13c503660838423252a08044fe819301b110ce848887b2202232466b8d1d2346353c94a913b198509f618d87a104fa4cfa20dc223175510662f0816d2af64f3a194c61316810bf63348acc81d303a457a8afc85bf0dec5d780c719090aae6f98fb4851309f459a838e800b001416f860a8363376427980a281b3468c68e408f855606c48c6959101b20e5403c9151055606c48c68289041a0a14a6785c705fa044c918914b035637f400e8329011e11cc23886cf0b3610cc3288227023e2694b1d80fb061a10fc745408f8226023c9528655134a089a194c7d91d3a3a7c25d8dca85fb0aac8c6828903620a141ca8079043e48c48a5912508e6440c238428984ca087c0c6825f072a0a2403c80d911ce357c1d989611a3a0f0c60095df111623341bf832519e503660d886fd0df60362155c39500f20aacaaa932103624cb48854289851206c43388395085e0f0c9ac832927150a260d88671072a10bc9ac880900f210fca1e88271e4e0c343c282fd10de28141fb9231143d06c620d866b1d1e02fc20d8419264246347c784e30a5e0e5489c86fd00f21b2c36881b1035e3d140ae8289033e470a297c3952272463499b441b88320e5489c918d072a4cdc06980eb043606ba20cd18d0a5e14d4270841b0f26160c2a88a7b01a6006c20c4583872a06bc89d89748837463429a84e10a5e355c20d918d275a106c1ca8975035d106e8c6853509c214bc1ca841b0aa30e5410f81ae8837106c065453b8f42153229ac3950556541c0d7821b2bb914be8c68395092e08341558a8c852b0a5414591731eaa41c2294c32b085219e228bc793060d13de0f5911b146d0f36320891b10d64f3c0b685e10a9e0f3427b88d8883b04140b8c17104750416098830f116210743de822317a60ff49e7887b2202145c670912b1b52)) (q (ReplayFast.packedGroup 6 0x411c1a286c1094a46fc39190510daa1bb43cc9055023a47f440d88ef18c60dd648780870a510d1606a814785fe412425284d1208e1e4c38f83751f22142c7a3844f028e054c2db879f20a247f4477890f098613c419384eb208a400404383c50732225c1a285ea8b6f1b84374905112ce40e2227c44f0dc22942285c793027210b4344844e828f1a0c34282ff209212942f983751f221c6438981470a1640044bc8209044625942ef450b828e38d4275874b0e76142c4fe82d50b5641522a6c1f12bd513ae1c385fe889f1e4c252852923a647f21bac793094a017409b852912161e7c8de90510dc211fa17fd04b24664004265844f2466400437784cb268e0ebc2d1905505fe521439484eb20a60a2c15787a520720dd4373929300c90bfe8258e371c6a14ac823807109960bfc27c8f470f3e40140a2854c85ff4d1c17f8e371c6a16dc3428e448b6f38d417f8e37268e16dc0cf83af20aa0474828881b1af1153682883af20aa4d1c91990011f22310415b82af20720c6c1ba83ad25e50bfe3779233099617942f48f910c024d1c2a6879f05fe4cfa2a6c5ed2096132c2a685170f9517b63009347099638dc71a85ec8c03412c91990010996113a2f4d04b2466400426585e9089d17fe0db8fba8bd3132c5618e351c6e17a42f6c8e50bf917a626586ef267e38dc71a852b208e179482a84cb209648cc80082b7055e41141ba83ad03721e2c7dd84f91c823d1a17fd05120aa400407f8f530bd20adc1578375075a40e418d82ff0f1d17a607f904b1da212c409b904701d64914025814c8bcb132c2e085fa889f3b4425881b7208e49c47dd439187220d3a190cf1d21e61294876414fa01a406417f8f84814b0c8458d814f0792222443580a5089e2bba2f1c21f01d5053e0758af715fa0b14111814f15bd177e3539643149117767aa87e322611746ac189ee8b9b17cc24292b88b97549429384cd0c050c865a28b1d15e22c941908b628b9346c43c3801e8b8f31941e08d3e8b2317cc6ea458f8dea59122bfc40508062e222b9c8f308fd096637982588a9719940ca9101124a47ac2d780ff165d13ce6c884f318a515262a38b58892f125c5ec454789e62c3a2a2c4a3093a435a2a1d0df022e43d224bc4f31839023624b808c8a7f125c3834535892e1c2a299c4970a8914c624b854a8a53125c2a44457892e115a22ec49708b9116624b845888b7125c22d450f892e17b2240c497090111fe24b847e88f7125c23d447d892e11f2286c4970e1d130e24b854280ab130c02a44b5896a0152279c70500a912de25b8054896712cc02a44bf8a66015225ec53f00a912c62588054895f12bc02a44bb8976015225cc5e500a912b62ef8054895712ac02a44a989520152253c4a700a9129625280548947128c02a44a18942015224fc49f00a9127624e80548937126c02a449989320152237c4bf00a9112625e805487e312e402a43df83ae182208cca6502310e8e25183de87430ef4294439d894a21b20f3c3c303cd0e6e33783f086ab12bc5a7435385c6280a1a1c14511250c063cf83008187030c31543138b922a3a188c6c511710c3633d893c85e318e41a142eb87820d5216ac2e313a90ae6362865e84bb005c2b941f98d4e1f6a0fbc23313f9045e2568054822b17a402a40fb841a0c142f985ef08dd038e039944681ab006c2a6408984422302028c2cb081210ac1fb40358112015200cc0510da6001c03e86fd1bfa151c50182a5003200d489c81f7029a0354175839d05e2038c05483312aea0eaa06ac11501aa001c0288dfd00321b4c37e8a0303ee053401a91391e9a08842ba82d501f5045600380511bfa006436986fd140607dc288814c81ab001c0288dfd0572006436986fd140607dc0a68035227213142a382310a220a9402886d308ee03547a691f320ce460c1d1825d00650356369805108ee155400382eb073a0bc46ed80a911d200ca01ac01903f2001c0288dfd057213142a382a50da61bf4501807d04e200d423b80d5061a0c4c08b80eb23f219ac22440d58da601440038dfd057207e400c803508ee151c13886fd140601f40fb821b029a252417a84850622045406a43119bfa1bf4501814d01f602b49e541f783f207dc07540359bfa1bf4501807d0a22053401a80eb004e19ac4be855d144644a208bc14d04ba014408b803284bb0144369800706a607c412e818305e2458a0fbc66b0da601448fc80071bfa0ae42628686823f15744db4117800e086c0a6914d03560fdc00e82f103ed006608b831100324e1c00380511bfa1b4c37e850d25fa1ac42ae815f0a1e216c2038f4c822f006400386d300a237f49c3850d22721bf403e92fd023e045c013855d0a1e08c47a687330ae9047e00380511bfa0ae40fc8019270e143428e84c50d0e03aa00cc00700a237f400c84f3000e01446fe82b9098a151c15286d30dfa280c019800700a237f400c85cd1bfa01f40138fc50166154c2e5401983f21914075811f0a8e0a9400386d300a237f437e8a03057213142c8858f0c260064019c0330a69006689c80511bfa1bf4369820907360e848c187b51c3608c400c825c87430c441d091388a1f15743a1426b9f4a3ba409b90aa8423422c1358ede83f304c400380511bfa0ae42628547054a1b4c37e8a03126a08440fc850f120d07e60fc800700a2) (ReplayFast.packedGroup 6 0x40e445280690dd215ca1a2c001209a169c80085a325460422188c001209a169c80085a3021257747e242ff86be414a15dc001209a168c2d382bb01b3000482685a50b4e036482a42bba9f64002137c001209a09bc82484a120950a7e374853c84df412c000904d1c6e38d408b83f1208e14ac827423f95f60082116c6ed0f524d74a5387fa80370dcc1d2801a82a30ca46f2411da3a614a2050c7a9014244d206cc3992001028649e87d680af07c406c401ba4ee40e2000c11d209e412c3cd80011da20544050904b023a413c00d8f91026e015c43e9049098a411c35b8031045a01f429489131222215c4aa879705164a0c82a86d90a7d08b676880a1023a413c81c93ed0dba0234980853480370004768904b01420474827822d2092131400d90471e8e1adc216422d823a413c000822d27da0a2c4b38151273242ec76880a12096017423f837511dd006e000811d045a4fb476881510142006c2f9904b209e13147a29047200200c427584f1236a1c44261422d80023b440a880a1003617cc825811d209e09bc81c823f1e8e08b482484c51e8a083c8239001006213ac2788914845b08fc1168f46847f09bc81c80011da2054482580a1023a413c09c802b06aa411c26290490db60174588808d20a2213c4b383151e4e46f411f839509024e8c82a426f80023b4482580a1023a413c02d826f1e8e04e4015808d10aa2554286426f80023b4402d811d209e1b74050801b0be6412c1169049098a411c35b80310a6a24544a6895509e2441c42a84eb1272023480082f9026225e2116c001023a028400d85f508f2056e82c83048207482c4a640018142006c2f9904b023a413c26984cd0212411c824806b0d6e1b6c08180012096047457d4103823a413c05084cd20921b6c00d85f30212134c823904b051625a47a384f908ea23848de815b12ce040a0a8c0a1003617cc825811d209e054426984cd0212411c824822d051607d44b489671e8e38ec27c83a2845b047482780a102a2133482486db09a6411c35b801b0be60424035904b0f3600062c385351e8e253c01f80ab225e009c00091fe82a34114050801b0be617d4825811d209e3b44160829f02a23e4409b8b0f038606f410e814d1f7640042a6921482a33b4400d80a10be6070c0de8fbb19ce400204cce3b1121006e0a882bb208e028400d9049099a3b44018811d209e1adc8258099129e44bc23a91b508ba3d1c27885610142133476884eb2002170c2fb420f8dae062628f90508133054404c801b2092047482782bb208e1adc82580a10a3e38ec82886d70a69054604c82bb208e028400d9049099a3b44018811d209e1adc8258f910f2e2144897845d0ac2493a04cc0a1003641242668ed120960474827828b27da31d496b80991f2204dc1a580ea8133412c4b38e3b0a75006e15d90472096047423c83050036042404c815112d23d1a0a8c099023a413c27c815112ce056e71d83a282a30474827847511c246f436d80a1020740e4034847e813301ac08e904f0db602841458099012e03ac0818151129e44bc23a8f470156009c23f800188ea3d1c71b8e350002019c03491b5200240e4278815b073e490420a82ef01520fdc10781ae82a30a2c08e9225209d040e36d86b711da23cc89789550a6a14e42fb856108ad006e15d811d08f20c1482380a1209e168c00d828b013203ac08186db08f5040e050811d209e1b6c35b88f312aa23f429a401b814217c42d182bb023a11e4182904f0db6411c82582ff1f22018c710921911da23d47a388a7007e006c81c8311045a03ac04d95dd02a601b40c4832720023eec822803b02a20f1441c8373020609ba188c2bb023a11e418285a3208e412c82782ff1f22018c90c814b1e8d006e827865d0262006c43e42ff8142168c08e904f0db625a47a3847511c246f423d42bb8142134c76882bb208a06f40e190011f76162c4ee8089024d0aee05084d31da2131408e82bb0be20bfc1888345057a0c54793823f072a0efc80081b71f76013c348844a868b04744b393ed049d0c46768904b1f2204dc075905902990bfe05084d31da21314824805d023a413c36d85a3090223bc48785f1209638ec294905902723d1a15dc0a109a63b4426290492096047482785f70b1616247dd9053005a06dc35a9001057603543d0887910c64fb215dced100ba413c36d828b057a27ac88483951f223c9c82840a1823a413c0508ed10892412a050c2bb208a04748278e371c6a412c25784a3208e4124926804512560ebc0389053014240e482a87a505160bfc24a81090ad61a4c28e8a4108e50bfe08e904f0dba168c2e1900100ca0df494942bb823a413c71a83b3209612bc25190472092011403880a105761bf43658352823b0bfc824811d1da2135c1a2904b0932411c18880450bde43f40844345823a3b4426b82ff20920d14823849920950d1608e8ed109ae17ec71b8e351579047682582ff2092129408e83450be6113c37286e920aa40e41569045038606f47dd89632001113e17f9049094a0d142f9811d0e2e1c7414584d1208e00c402e89eb1f2211fc47688ef11ea44bc48788a710ae023409881391e8e1a14341844f09e213ac800897905f2248482f9038889f38d422d84c30d761e6482990510e5e08c428c91b0828f474c299411d828e0bfc82484a509a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1584031808c8057006c768805d08fd000e00d8ed1000241340e49045005641541cc81c51f76055402e88ef11e223d442f893110ae143c04685a3000606bc7e281ff02163e42015c001209a006c76881c51f7609a494c85a5005623c47a3893124d6158428740138042413c362801b1da20004826828b002601042639049038a07240438fbb208a013c047847720721584374805b258e415494c85a511e224c4287405b80363b4402e904b0f26047423f404180363b44000802d2099004e00d8ed100024134009802d8976412a009c4f105160084827801b1da2131c23284612092412c06c903905261ba4822801320aa0e641e2801b1da200048268e37038a021c7dd839d024e10f47c8807302e9004e00d8ed10002413494c81c5010e02144768fbb073a2164093926b1f2207947a38013014e0342010c01b0e02008406c93ec804302a40208021013225344aa9107005a016a04cc01b1da20004826846f0e02026428640418036000438086dd0db240e482a808f05824552016c01b1da20004826846f08c200b401580411f75016e42a80a90042016c81c80d980363b44000904d0392023c822405b80363b44000904d08de118402d81c512724c540468fbb05f20dcc09381f1084902c6891845a80430084054c70100360004142402180363b44000904d004223a4033c1c51f75008600d8ed10002413482986b50042072482240218042412403d801b1da20004826846f0e02023c81c93ed00b61b74a79894d12a6441c4989315038a0dcc7dd804f22ea452c2d1850f0ac20824414926b2a52085410c80ea8043006c7688001209a11bc380805d0db607140e48fbb208a013c010810329e5018e0158041a4d63d1a010c15505164fb403c83951ba6508caaa802705a2048200dc001209a09bc00d802109aa132482790490db60104031837300ce02a4800808f073240e482a8069090223c449889170a1e59dc2b087a518d2414a054c06704de0084264904909aa413c36d801b20960004826900311e224c4287856100db1b2c0ed406789e201b4137802109e2132482484d5209e412c8008067112209bc01084d50133496c827406d80c60dcc020826f0042132482484d5209e1b6c022801b20960004047903900d2120447788f5121e229c93b828b266204c4299406384de0084264904909aa413c36d80450036412c000904d00c63eec0dd9001021223bc47888f3121e24c44aa850f0ac2159c829964f09e21e6c2868531051604c4998406380420114031809900da452c10b87da8133018c020826f0042132482484d5209e1b6c00d904b00024134800900311e223cc49889550a1e1584562818704421684136828b0baa2574944905280c7010413780210992412426a904f0db6412c000904d06be414c35a80632002400c47989550f3614fa031c04106be414c13780210992412426a904f0db6011400d8001209a01b4047914b02aa40e4034848111e223cc49889550a1e25742b0828b23ca085404d404184de0084264904909aa413c36d80450036000482690450382071c8008fbb021201b40aa88f11262143c2b091e5241201048a5821504322302020d0450082000482681c71f7607048008155004209bc26a904f0036132482486db021223c4498850f0ac247940f9806d008a08f490488f312aa245c229904b06e60cac1b486cf11d213c404c872f04b24154b3b868d0f4653cc04982948083000482681c71f7607048008155004209bc26a904f0036132482486db021223c4498850f0ac247940f9804500da009c71b8e3500d2018c81c8f91041202c4054914a8043411c00d826f000241340a380211e8e010482480d9021223c4498850f0ac215947dd81f12a1649ac51f900a8213006c23d826e81b30004137904700423d1c02084d920921ba481c82af269216dca6f8108808309bc02084850211010606c826f099e413c107804081b301c496040418d6e09bc000904d05164c8c8d68fbb129e28cc1c381f1225e40042788457038215842b1904505fe061a010d047028e006c825826f0002413401b84f900823e4403580210aca3eec2d0828b01b2133c8278475225e253c57d850c81b3411c0a380411f2201ac000904d04de006c01b904b09f200842b28fbb0b420a2c82484d9147e0abc822903900d21ba424088f5114e49dc82f894306e60be44bd9000804300842874041a09613e405c801b04de03fc98b804101b204220a3c01b209609bc09885b50292052c7c88f4709f2010406cc48520910106031814708f9006e2d185b500350086497845880370364000801b208a0084800808f2072168c08481fb00824124371818881b30084800826f003641142d181090992412406c92a28083412c137904700823d1c0fd9049099e08fc82741fb80364114137800108f228fc15d40418042400400d90450b4604240358001209a28ccaa48fbb05160adc991904e804309bc000904d0b4e4124267904f0992411c35b801b208a256499690390dba168c825810915f601ac010853f1e8e2534aa491070516065c896401b8b460424035904b04de00048268e371c6a006c82484cf0992147c827904720a22bec35b81c70dae008429f8fbb1e8e254402080ab121e009c0ac92fd098607ec2788a10803709bc000904d0b4a169c82a900106220a2c1a283a50036) (q (ReplayFast.packedGroup 6 0x22610082230176022401a821703860f0443081af027e04c413e80810e3e0af4809813912923ce209fc0bb042e0f040d7822310c20ab409f9013026e1e847938f848387080411180bb0bee088c0448131017600d404080a1042e07943a7871f057e084413381c3063a0d24116817712f2055a133c2c105ea09ea108c081026206f4430821104f60d2413b920282ef05dc0f88fc52a5108b68098faf027207c479c4201844611520f2c22301a902ee0f28223014204c446080bb11621d8c7d38137215d079611181e508a902ee10080ba83cb02ec0f282018be200d20f2c1e5044602ec2fe82a1027d07961118153017617f40408131042e4cac8a9848503ca09f438f905b0609079683d94a111fe546c79382bd0e3e09f205dc223010e093c83d82230026088c05d803502a60204050821703ca06cc918958f0ab625c4ac894c50d8a0d6c23b41e5806a088c24281530102085c7188f89149e156c8be84da838b04e47af81bf1e7106ce04080228027020400980f103e206a60e281579f0204dc7e840bb817604c410b813f1dba00d4337848511fe1e04a438376827f088c06940bba11e00d2050c1dd0176088c2058657102e1b244038131101e09a4214844104fa054cafc8157076a0fac39c822d014206a4a138c4a814308b413780bb0446054c098827d0816203c13495f9085211040ab81dd0cae205c3648807076a0b441f583270e961ce410b81e501420b6c1008447017203dc54c82890fe6012c01a83b11c4e06342ed81d10b1a21d409f86610c5222bc36f40a18cae102c40b8131044609f40a986c90fae1eaca2b80a1045a09bc05d880f04d257e43a584290882055c17c81b303ba0c9c1ac82170f021e84620923f00fe040c0c685db049e021c2c6826720aa206c775426f8262088c13e840b101e09a4afc82f3086e17aa116c0bb0446054c098827d0816203c13495f9085211040ab81dd0cae205c36488070e960be40d9826f045a175c2fb845128ae1f5c14280f10f56595491f422d83ba102c32b88170d92201c40782690852110413e83b505a20fac39c874b042e1f0c10084470d3603dc14487a10d4e08b41d8426f802e002c1c6426984fa1e4c06540bb844602ea12cc66708cd02ce05980ab22610906809879b202d08feacd8dae82333bbc7758ea31036046211ec517038e2d6210dd0f321ae12cc87841d78976128408b8efa820b377c082823a81fb086c4168b59168603f40eb80ea81fb03ac40c81ff0cce2cc45128aed29c6064c5a48b2d1112222c4478a5f10d623344ca8b51035e10cc3fc91671bc20e046a291f3163602e43b280fd0f422c8c39e813304722c3a10dc5e31602109c0758add16861904596966316a2297c27b8b4883af087c58041d5abd64b620e6c41f1b5904ee0ea8ae681fb1024165958108560d5c5dd408f8be64b92008c21b11820044047941b068e000a047c21b042e1814075813b04f900460088637042e086c1e084092b31004610d80eb042e18140638401078203f444088b3282208ac0088271011e566207ec60501fa293201bc5e10c7a05b42a7866303ae065421383c92cc620ec74a888911161f7c435891b10ee212444a856d039a16bc1e686bb006e127c22d88430f7d087621388b4842b0b5c96692f4841f01dc18241fb8bc22d220f9cf5b211604d47ce40fd81fa18120d6d0a12b6606b20e4c2af0631071e25e84bf1ae905260a4909680d301a454941c18382434c77e84a9219107060e084b5093e43820e0cf0709363c420c4c5151c8a0a1a0bac0351dc90526772849f213d051e0cb80d08257147c18241299d72128c75941278252049c25884af1df104a685f8ef5096e4312093cef108924302091d033096240a2090d1a31a79047e24f902c809b111463d40318062439478b849f21ad00f60269362805f412c017803d1df900c601890cf094a3c0a018c4b1006100860108c52823b2f040b5810b9a0a05b45cd4109822a2d2200dc01b213242a42588ee6820725c41cc8f8881fb05ac07640d9886a523406a40d1897200d40e840af8d5239ba056c66d1012191c0ef84e70c5a03f46fb85b90a3e1bcc3d7821d0cda191c10c81230252090405685f5284a003c6b580f2815b10ec2fc92bd08d227a418240a98c3a5152053c66b0c8e574c3c092e5149604ac05f87a126321d1c3dc8592813317cc892408f87b24afa046d07b044d021619e8ff880f71ac40cf811f14ed019e365963e80c73d9c7ba84b31ee5016e78284991e1d010686c90e7093e3c62018cf0d09323c5a016c337061900ae3359229015e477a010cc370fc2319a00dc01b0976045c770401b9dca12d484b4013aa520534075400380363b440019001000206fc8264003803600048268ed10006411c25a84db0002413400d8ed10006411c71b8e3500f6412c0e281c91f7641140108f4709f204e4009402182aa011c4d88027015a0d3c1c892a68027006c7688001209a000c82384b5039241140479039038a3eec825807b0062004c8ba8373073214cc82a890d12161b9c897896f08b2116c2f092d28027006c7688001209a000c82394c50969000e00d8ed100024134016800300363b448258001209a04e409b8f471f2228cc03340038042413c26390490026006c768805d000241340e281c91f76411404790390dd200ac47a800310ae) (ReplayFast.packedGroup 6 0x120d1c66b000906463228004830308640024179843e00120bbc68700090596342800482a7192c002414f8c9200120a6c6470009052e3418004828b0d94208413f82960a12099c6ef0e4104961128004822729049fc4111800a191c8a28145238103de6d487e11a7d03b60028223077a2ca2075c8070ec6373c6d882e5061d0366972800481af4094816849d206503560e3823d1685034e2d481bb1d75033e8ad80048197088c00240bd880e0dba002c00501a901be0018a97051a0a6476b401180de48e2004c99307010016069877d001203ac12a8793000a032c06987810456033c3c48011045202f40c980d901ae0f0c12780ed23e61f7409988d1111e577c23340ed8ef21a8a06bc0050f26032c00480eb017a036406780d701a61de43b98789002208a40c9840708821a8c1f187c702f20604acb81e706d6009c17a824f02c6049441e808b277d033e3c980050196002407580bd080e034c49f80cf049e0f0c11084410c0a0f8c1f383e901b209344a5810d11ca252c3fc91f281b31e24008822908ce199c512877a819f001405e84070f12034c145883d019e550411593f101b1033e07686370f260014065800901d60884302864308061e2400882290326034c05f95511026033c4bf89890f96440487f95df23424f3c32d88a90ed903b61458637001203ac05e840701a602fc0768007069a1f8c21e83f7232e4e9c0a640ed801203ac12a87b7000a02f43c4801104521e4c0658193080e2104076832301ee0dba076c00505161e4c0658403002208a442081d90f12034c3b287ff01da08ac19d82c5273503b600481a301d502f6002801104521e243c980cb02ca02f4088860481a71e4c00280cb001203ac00887a11dba08a43c4884101a6093c076816504aa044612c8aec81db064c00480eb0442181407680f782c60964b3240ed8c86101420383c308820f8c507836b056a1edcaa88813017225fc0a6910101fe0732069c0050516002407580d3034608aa069c00901d6001476e82210c0a03b421e87930196034c203883d05161e240088229032621043d082f9278203dc07f814f188206ba07bc2610c8610140c980bf039a2224446888b10d6260445d88cd1f1a204c249837f02c61edc31b832321020dba076c0051dba034c203883d05161e243d0954104564f0406cc26120dd034e3c4801104520024075816504421814ae78466818b04343fb400595ba002407580ed044218143218165069608ac0088005045239e43a8400581b203b400480eb069608ac069863704421814008883502ca0f7c3e5909110f60314233866f22020024075893f1b5e140400240ed801224fc3f64005800a03fc0f18f5307ea22a2069c0d915ba0044004893f01d60d2c1158835081210a405e86052bf211043a7832706a205948e7887b2202034c23388b1049e03b43b282291cf236bc3a880ff188103b68e7887b131a440400882290cce577c73c881f031a1d443ee866f0aa6070c2e9808b0bb60fca069c165017a18143a78351239e22144c58009127e1fb41fe8812818b004411440bd80121382050c6cb05090236273866f0835010e8c5800b26c9004649680098022054c00483470022054c004941b0005004e63a947f0a4d00460088131011a004a014c7811505004e00882290f12034c3c980cb101e04c40088edd005204444fe866f02a605941ff831d0026102c0ee832502ee064c0d987dd10e6072c0e8816302de176c3bd86510aa625c42cc859b0a1226b42be402981a61e4c06587ff1dba00240a9860510ba15fc321822902ca18dc233878910825154333832510f643fc05483d7220208ac16180431b5d00460698edd026207fc0088217022600a4302832f0c8603b48e7887b1192119c44387888053034c3c980cb06e6004407b81310142089a004c0d31dba04c409f8011044e41ec09f80110262089c05087ed02a60594069813f0262004411380a1005208ac12788351252119c069813f026200441138153005208ac193874f0026102440182290f96076408386670e0608fc31f89ab111202e405e84f5018a260451b88d907961dec3d3865103fa058c9bf818f0322065400441c38be2154c08141998f42288c182417d89323b0a09fc0d31dba054c09f8165033208a406987930196054c09f81650262089c3a78789064a1f74088826d07fe004c18e8193036621cc0e581d102c605bc2ed877b0ca205f42a9859b0b3225c49f941b383261ffc17d822b085614b20ccc78902ef08a412c84428223054c0b2831d0b46044411493f50f1104fe06987930196085c07686052122119c3c4887b1192221c0898750826f00d425e814281ef1504008878281770f5460e408987722ffa009c223017604c40438089027e230409b82170d4e05dc00980f682ef18d435785e7241205bc7e940f7817604dc040840b0ca205dc0fe40138026194410b80bb026204dc35381af011200d405081dd015625e47e283310332057407b80510052187c9824137811206cc0f88136827f022405d821720f606bc09f81f1036504fe05d821720f606bc0448137838a399a044c08920f60802044c5db044604c405d8035010e02844fe821702a6022431486350c42199474188790bcd022610b8223017602240d78861006a020409880d50e3e404c09b81391f0a3ce42cb85112401))) (q (ReplayFast.packedGroup 6 0x11248164085810a431a08fc17d204a047c762417d82fa1294258902285f712bc24c902e823b1a9c09291b88217042c19c816f02390bce17d80d685870d7c5b0425783f603b46ef8ffa834f069c59683bb161d07e676484a31d8904a609481f91fea12947fb423f8346148a0fcc129066211247f841b58a0e41fa0a5c33f0585022e01e85f8808301046e584af1b79010622484b11d0d00f60e28125008227f40e180a3036a00f418280cb02f2052c0c8808b06ae1e842cb93530b1e3b748509529068e0654091c2f3024612dc224902481170c14045964504ae47a2045c9fd047e00d404581f8847f27f41798195047e2c0212bcf8f2c8a163c2739145059a039c585423f806a0d6477441f98a92048a020c1c3024a028c0da803d060a08443e187c9144615e40a581c5032223e44038f8f0f4202fc97e831b05fa3b9411f80d4807b052c0da81c3024a028c0e2872903f2095c108840d11f224dc3a6923f088200f4a0d84e30dde10a4020806f0041095e0fc81c3019605e40e281b5024a028c4fe86c10e4e4d8c27186ef2c36010409e825706a256ea12bc02118ca319c5ec8b7d15ba198c40e81950e1a30ca0fcc6c104ae10f40e18179029606d409280a3038a1c9c933936309c654cc02082fd03f224dc33b89fd035e008444e852102fb05f476041f983861ca439386eb024a028c93381b509c6032c0bc814b03f209741ae874f01ce4284913435d844a310a12ec74b0e9a03e20fcc1c3038a049421e814b0e4e54cc0519267036a4d8c17e87290dd6032c0bc81f9079e1d2c3a6811883f30f1405186eb09c60d7412e81f907620faca1d922686bb06449d4859e84af10f40e1872902f207140da812501461b1c3b78a190e4e586c27186eb05fa1f8c05f835d04ae4f9c3a680e70d4e27f4995952906c60d921aec93706ba42049ab8c4286e7028c0a4408b81160654579435f95de03f45af41b5824a070c051814b02f206d41af8373038a00d41ba846b0d4e035477483591d890dd60e188eb024a070c051814b02f206d41af8373038a00d42c4821113fa46ec6db8ee906b2125c8f5888b26a221dc08980d107c20ecc1f4844086e7070c36587a111d602fca94836b115211ca1b5c78126550d7e0da81790b1208440e1812501461ca494886c5251e1a7437588eb2a520d7c235932b081e1d821afc22526c906d60bc814b038a04942c4821113fa070c051835f06c606d4362928f26c61bac41180bf06ca1a9c1b5936486cb3b2c9468ecc836b04942c481c5042227f40bc835f06c6070c0518365036a3b243d08548836b0d7c0bc81c3024a028c0e286a706e637246e181b5094636fa1b2c1250b12071410889fd02f20d7c1b1814b0aee070c051819106ca1a9c2c783731b7e37242518dc286e70d7c0a581250386028c9a8836b9b72044a1b2cdb51b663b14764862d094614547614363832a2c021afc1250386022c587435b894a12ac81942fd811600d4587414986a20522170c2fd05c10d662798195092d0bf617e8499095e428a1aac07106a90d5e3d080bf11510d569a38353a6a61e821a8c351093212c477143519dc2129484a434f80e239149a94349832a08ea1a3cb05160603f456f434589a626ea09ac99f00e240147e88e0b1c0e3f547e68f29268e045c27c80cf1fa62d0c09a826f1f010cfe19f84a3095e3f9219fcff509323faa19ecfcd09323f3a094c1291d690cee85c90a7094642c219bc1790647302c1d983c30782340c6948bbf1b1205acaa1405b8646463a020c04100b612c425290d085c30b8485543318956128c75a432f9ee63da424c8f6e86533fa477f81b7204d0c9e7b6849b1ecd0c8e0c880d8863b053c0c543198c4e18942bc9156862314147e842ff8aae17e216dc2db05fe12bc24c90ec85ff433c25190de85fb425c84d84a321290b0e1618ff685f7128c81442f59e763cfc24c8f3c85e73b1476084af1d910b8684f849d212d0b6e879854521c900be017960920950b4603b858285873fc424e8fe685773da42578f788543310c3b087312c750a76132811521a5075e67480d881670a7405941c18382075c0e082a11dfe126478442af895a432c7f9856921d50a860e084a50962432a042c33f01090a7615083f105390a8615084a1022e4332150d0d50936438a14ec0b3094e12cc864419b83361c84311920e8337072c390851b03350a5636491348437086c2a183f1095e4372149cf63215e04e4776428d809e45b2059c0b321a6432c25190da816702cc870849d21dd02ce24c84af21d100160598004811f023c00242899a8e00120a8c15100090a1e2ee8004814f029c002427d8b22001213dc54b000909de2e58004805700ac00242758b9a0012138c5d1000901ee03d80048133026400240af815e0012056c0ad000909be2d6800484db173c0024269a7ee0012133d2b9000903ee07d800483ef07dc00242598652001212ad1df0009093e17e8004833f067c002424d853a001211fc2e1000908f6747800484670d8c002422d89be0012115c275000908a65258004844f28f4002422594ee0012111d1c1000908864df8004843f39d4002421994be001210bc9cf000908462ca8004840344a400241ff8c0600120fed36d00090796892800483c7499400241d9846600120e5c669000907162f78004838717d400241b38be6) (q (ReplayFast.packedGroup 6 0x10bc8cf802f0812284c22082b107864ee49b3821907a2061c7e8402f80121d7a014c009005204945a180d502e900a60698029005e0c04a0e402f80120f346ba4029801235d4014943101060efc017879b027209ac10b8f610a3e056a017c0091aea0efc3af9401265e0b6485786b30d961b340179097113245a422d4029810e50c2004c029023e015c00480f10f420a2c4b393ed0a3e08ca078c009023e00a40bc812518122d0c0439529037627f40ca80cb035a3af2004c0570f421d9408f80291dba35e462480f104be039416083b307823c9c6918179024a00245a181bb13f903c615e82bf046e0f0c1e08cfb1a4605e40658c0922fe2ed2072c2330d9a0a94aba91372409015e0bc805701a704945a1405780521c64389811f1dba02fc02b80cb01e2039406981038262241c011843d087e0e04039897907162b741cc8217004a1d8c29b40e5826206cc0478259120e1854011810301ca25ea078c057019600a407881b30432061c56e8e3106a103c6014821701963b740c140d38386060a02bc029023e015c06995290262032c10b8ab881a704c4014811f037627f4a9480cb035a090c0e180f10352034c75e40578052047c0dd952902623b743fc8add037e070c065805707a2055e0ab8eac837f3b74014811f03761fe456e81312a52032c02b826d030506eea948131019606cc10c8ab9214256cc07881a91d5a06ec1e88ebd15ba06aa08fc029023e06fc26b84cf04cd06fe0bc81bf049e090e0658242849f085c01441bf8fba1e843b2812502f23b746bb8d791812109c333881f037e264406589fd10d62ed410c8e851ac9090e0148d6518123b746bc8667084e35dc0c18bb50366093c0b68242823f049408f41839aee2ed46b28d79181208746b6411f8052085c08f806b0b4205e406581871c5e0c24b0b411f8052060cac5811f09ae096a08fc183023e562a12dc4cf02f20d1a0c1c0cb073e02fc5a1806d024e060c158825b1aee2ed420e81612aa1096e204817923b5060e01480cb07a21c7c3d0851923ae3b740bc814b14261d248d3897b03461de4af6816503660b544fe83dd071a3ee20a5c1790a3204341018f27062a57e4b0b81a32bda0f840b281b32a3d049e1e187c1024d047e3d0817906d5010e15b8179023d00a609280430052086483f80cb0576467c06283c306fe445c0ea8127880e11041f18a0f25d240f490287a0818b032c0c383d11fa203143808135067903167e880bf0f42052c09a83f1095e383c1ae8fe8808700a406582190576010c1e183d1030e0494033cb43006a3ab2021c2bb00861c5436082e30052086483f80cb1dba05e40928b43006a019c1ec80c51aee2ed46b283571af2302456e8667144a348a062c0bf06fe05e410c80cb039609bc0bb8907030e2b7488b80c505d1019e5a19529157203e47568a2d07a1010e014821920fe0aec3d08305050a1bd4b2e8179017e048c021812706b9010e1e08c090326348a014c2bb008600a43d08183060a45ac15e82c100ce07261e08f26830700a415d80431dba391c0bc811d01ae0f7450983c106b657e208fc37f023d00a601482bb024a05e415b837f023e010c09ec79f0a4d047ea90842b0f020722014c12502f20aec360804300ce032c014935106d64cac11f840f24d900a6021811f07822b741bf802912f2585c09e932b0305047e0d7811e80cf04945a18179008654a403380cb01f206b4509811f87ba047a021c04304b6462c5619347019604941e78b4284b73e3c3d086f50b1e0b1c0bc82bf02460f041ee40439f1e45ac9a8804304b50aee1b983d726a241fc033800b043200f402c804304b20aea1ebc12506e62d0c05183d70f42165c3c0952918ea1f8c9f68c4887b3032c07c896529e90f5e1b986ef267d0dce09281a306e641fc1eac191007a05da1e7d0a12a510f366bc882d1aed06a60d480f087971f8c06743bf877e1e643cd90b6877f42ac3ca90ac87771b243d492e30fa61fea1dacf8f04460c5411243af8a720324a9c877487472f4c3ea8b98873b2f4c1cac82d17a90e466c4882d1b0d0e3669187e11af1011e0ac963523ca011c067438182f206ba1bfc3e514d50a460b082911e9d0dde2ac85550bf10bfe2ad82fe86eb054c8af436f839636e49f6917126f90d964508d7480bb017409c8e4a86c70fbc153435fa0b2070c47542a787c20a9c1b7435d82ca39121adc0b70693310c08687f4867f3e141a48fa6865f227434a8c10862f10c435c8fd881bf037ca0e41bf884e0c5c1e440d3837e034a148cf691ef23d647a08f7d0d7e0a4419f43278bc2393a15dc7a10d964d4c37a82e30016067c2394117865e0c9c25081171ec9018e03182bb07e2045c7b54359897e0994659432186420d6425584a31e2d0d66786844921c90d5e3b1810500610d4e0d188d684db09b444f435184b23e221a3c36b03ad0b4e16989f285e31784178426d8aaa1ea4136433f8db21c248ea8064866301c41a9431b863612942248e928637372c2518dc085fb2e747154297894a0a5a0fcc821033d05f60be81f885f7153c0b688950c7a2c9a179c1b71fee12dc7f342c989ce068c3178224837b0b24118413d827a047c0de81b91fba3acc24c8eb08223044480280ce82cf059c6968193181d049e0938041037a371206bc0d705f60bcc81141f983f23b0a0bec35b205e) (ReplayFast.packedGroup 6 0x5f689c957507820eaa04fc80b0aba067a034c09f00d105d605f841a82b73bc47ed81b7203905466dd8dc3095e372209fc1cb0c4a202c5fb85d88277201c0a7834e82731de4016408d8dde0534273879f011a18ba098c225033e3f7c1bb894a80d701ac107412bac4e47aa094cf191d8a0df476d4123858a031c0f7411d953e122a088c08d231d039e3d481e281af0dec09d405b80b61d3c0658207019d016e0738179023a035c001811f00b6032c8cf405b832a065c06581110052016c0748a1311ba03245b34111881a57e444e40e780060c7c4fe8b510246467c3a68a6d1c8e016e7b68f71095e3d92001c479024a000c08f805b01ce0c7c4fe8b51233e1d34206817914da391cafc81af065e0bd2073c47901ce04442fc80b301b21e7c674411188f2000c08f812502221e7c02185268223016c23c81a3264e039c001811f1dba05e408e87a101ae1de42d5844706761fe4509834881cf000c723805b8006049423c81a3245201ac7a480450221000e23c80e70006068c3cf9318800711e40a480e7231e1b1402d808b0e2a0b8c05f85770005016e02d80e68007039c8c781910346000c3164039842227f2001c0e7231e1b14b1f808b051616242b0916b057213b411c87a302520a4c01a800300723ab2094c0e7011613b411c918f0d8a58fc2c4916b08a604943cf8129117a1ed4a0e808b14261fe2094cb4309ca2c6c0658aef22ce190449340e788f20834182808b0bf215dc2c4819101ce0c6c25184a51b92067c0d1862d09da45ac15e82c10f421b2c9a88a2f0f02002c67e8397197d039e23c820d0bf20c142c581290aee022c0738f131d3a3a6c0cf916b036e0b0415e817d11464d42073c479041a17e4182857709561b6c6e28dc301ce067c8b540e7841a17e4182858906421ad42c5812901160a2c3c9904b04161ff2037c29f24ed006600c879f01cd0066037801901ce1bc414580130d821234171812b24c24b5c06c81ff02a606441858575030e241a095c6c1002608fc4b283d324d902260d7828b007a27f42a883b9011234a46a08ba1043a34fa000c28f0001048e3a589fc823f049405140f18d96288a028c2dd00a10386012822280a30a2c0f2803d0032139c028822501c217e49b980f106064df4426829706dd03860f2805101c20894273828b26e603c408f8f97050e10f4840411f803207941458051044a4dcc07884d327d903c6111814d228a25a418240e1844a0a2c01e801926e63b640fa8303079501460f2828b007a20fc00c84e7029a0144070933b098a238c0fc40e180a20794145803d107e0064273814d228a0f2c96088e3033e208426593ec80fb10fc51a4051824a079400c828b2bba238c0cf82ff098a132c1e593ec807f033c26282268033068c0a680bf02ee0a2c078807d007e4cec08f801918ea139c0a684c5024616f41da403f851603c40a681a300fa00fc08f914502560b7427380e10da216f47c7819f18ea4a0c97f92d7071208a409891b100a208445404131804a0692095d2c1050903863aa8697029a451414580f118ea4b5c070801d001e032c1a580f281c30a2c01e82dd029a4514078811f003201f427380e12a92048c199819e82470e14000411f83ca03d63609266807f0a2c01f80f10dfa068c0a686c124c205da04dc15d02be0eaa01fc28b003203c403e814d01ce4cec8a2803f01360534078807d2676451401f8dfb027d006607880190795039e073800305320a6c77440e781ce000a078c22312ce0892073d49f1dbd02ae1d985c71b0e3294670832503d610ac165887b02f24e2411d407782f2302a02bc5c3035d00960558125019605e403b80f92b660e7c07a838729ea0f64204822b0596012c02491e9276a034c0738057050a05948d39481004a1b24078862507de167c05e80eb023e06dc705411f9c06090412440f1817e0b2c20480f100a1009605f842b05c60094078c38f1fc24e4a02bc07700ad034e180812a80ef05e4065812500ee03c4035834324061e3406940f180ee147c28883050dd61e7c04187208183136c0e040778a22139c0a68179019604940d182251616029c05f8077243a0d0c00780f1023e1b043dc92fd0182096208fc14d0a22089406581790346139c0928b0b014e02fc03b8343243a003c07889c9273e507414280c10c4a0fbc403880d06da167c05e811f11fe170c020812305e603aa08fc80702f2032c09285df13fa03ac17e811f1c52380c3cd8248823f201c0ca80ba818309bc97e82d10182085c10887ee81e30b343778807042203041424077885601dc177915d01a710ac0bc8125081203bc8d58d6b2bb21ac2041c1a300ae05340fe84e709964c9c29186c126e619343cf86eb017e202c8d882d50c5a0844b0d87b30eb60144030405782f2032c09281a301f24284ad994f507b2102405f822b2356469c360899906024ed43ac805101ce43dc7f0838f25ad00ce0ff8277042e54c4b0b932b1f8a0614019402f83660542014c0d30052015c0048d75079a00bca0e842f0812110415b86c1237d015e02b8131005200246ba802f08120f34b0d842f088205e460480cb01e207dc041819507320902078c179081210bc2208d75036608648d1825901e20f0c1e88187062103c60d994ef1f11020e0bc838107ba090202bc0091aea0f340148131014600240e3961b0196)))) (q (q (ReplayFast.packedGroup 6 0x448c22f403382ba139c0d18fc50a49003e27381a3001e14940128038801f01740078f1903ca17e46e28dc3033e014427884cb098a3c4c0678efd0d6e1b640198eb529e600ec058400f83ca04946e28dc3033e017403286f9284a056475a8017001e00743d78ec5105e00fc3fd87f51dfa07dc0578d6b052a03cc78b81810ad206546054065824a50943d784e70346149411281e527aa3b7489d80ad2c2d01766e28dc3033e01742dc81e480bb37146e184e7029a01742de81e480bb087c78c8dc51b86067c2ac81a309ce053471f8ec500a254bc2928f07090623d445380651db601d437b803d0096398c049403d860a0e6c390403983ca37146e1819f09ce01440a68e630072168c2de85b90ab254bc78380931db604a40374039824a3b140f2814d1cc6139c2898dc51b86067c0d185f9098a11942928f0700f600e40bc9616807304946e194250abe3c648d885ab007100ce0f8804680430cbc0d787f92035007e00081db20b64e1c0058cfc80330e346b64013824a2cc40c98b0080130494aee809480030024053800912ca00243c087a1002600243c0800101ea149a000c125001200641e9821120ae004c1b883b30e72103440786c1025a0f6405f842b019603fc01e85db02ca00843938231005a062c0d9801f078a01fc8c2818d000203b45a881cf10e621d4880886b23d6530a000c12500121e0400980cb007a061c0008a7905f21e4c019881b00ba021c08c405d824a1ae41698f3480671a3c3d8893312b5000601e8001024a1ae41698f308043049400980090d8200641e9926706e200f4389907f0291006e0928b1b024a2bbc3b58b488033004c05080a28027049400981a3047a00243c083d503fa05dc0eb81ff0c2a18640a99337025a2594215810d24b21b0454d8727274a54c42678add13fa061c0818257034d004e0d1823d001225940504011a0821d8a004c17900361d3c004877d00c2004c00d8009017e029400886a30e92202c00c808b06ba034a00cc12500361d24009803d00121df4065801900220084182835f08ee0daca9481ba8043004c0d9801b001202940d18515004216140b2814480430494004851f18ea006400981b313fa029400d86a30efa02fc20480cb002206eca9487e305de4fb47d580210ff2227480d4013824a002400c8011034605dc0c88013041a0a1428f907f20b245b414682752a521a9c4fe81fb16d5004e004877d00c1002609280bd1dba029400d80190022068c3c980cb0f42102405f821700261a8c01981b309a2132c4fe85230a4e489c311932b004a01ccaf58083117a0bdc1f28009161e00a404483b100ba2274010903481131fe49ae8e1108620a4a004c1251dba1e4c290800900ba1fe49ae8e11020a397202ec12513fa1ed41d887b7113a01740a080f72be2046a041c125036627f426584d1017e102476e879327ce0bb470893810ff210f47ee889d00ba05040108087011101767669031205601747a14033824a006c20487a10196068c0bb81d703fe020c30a8489265646ac01982f7087a4f9c1a6822e817b006c05287a10e921c9a052c0110ef202f405287a081a7083407d808a817b04943bc869300223e2c38995d7090e4cac23b803d0419029609281a30dda1bbc2918527244e188c99580e326ca022c060401b8032006c050c7790d3e1e843898c4307360b2200dc1250032004400d81e509ce014405f8287007a02843b98747161e079401e80510346139c0a680cb05c608c40cf91b10f66011c05e84310d720a4c0128156814304940f280cb0346452498c87a1099609c200dc0190022006c05080a30f41028609280110032006c01e80cb01f23b743b980a1014a052428f952905850296092801b0ee6028406580f91dba06cc4fe80a501a654a2050c6cb0ec1006e00d92050f3e028200dc12501b2064406581ff0f42075c9959617248a061400d822d1f8a008a051c1a3021a1b041189261264d006600880a3032e04943a6802d2836068c11e803d0e96032c00c825d030e0b4c35c8f28832f049405181a3047a00f43a6869f0d261de406587a10422103422086ef0fae0f8c44192268147068c11e803d0e9a065c051869f0d261a7410a88070422103421e80bf236e1f5a051c74d029e068c108840d087a1ce405141978e9a053c0d187730ef20844206843d0147185c05f85c880230494a9280a30352133429380110ef209542778735034648a49bc917b09a6135c01e85db034a065c76e95dd01021e4c06594f11c5e07040e589fd001207a470884290ec6525c3458317076637c40f781950476427419f90a51c5a3d8a0f7cfaf03a20b94085887510d63e7c5cc41e9824a27f43fc81e9113a06fc0b6811b203507a61978fae839704940d180cb0e9a00b4108840d2836185c16b92e30b923eac21e81f505a61ae40108f34838304945a18b5103761d34016840d0c2e0b5c5948fab11ba0aaa0ddc125058506a60929525014606940cb81a3047a27f40d484cf133e122463a8f4b2a92168406780cb042e00240dd8b0f03f641d20ddc12513fa3b740dd83a1024a27f419782ab037e05b42f0907516f906fe5df8ccf181636245388d8683771d8c1b08327036f03245df41a9824a549413341a5824a577405182750129065e0d994de8097012c0f44091812e0244013414583c21a8c3a4873d0289) (q (ReplayFast.packedGroup 6 0x14c3cf823f21ee1394311805d00621d340168211081a061c3d495f90bb206344bd83d30766006c01a81d110ea240402a83d100cd015631c826506f6140a018c1a3024a003c03d80a30022009c02980cb00de1e7c11f862302f20f642b08001005249b4509896512f6489c2ec95eb226a00c45bb83a306b2377a029c00f027a01ea013c00f00f604f4092807b00860002011c125001e028c03d80010182010c13340118346049400780a300f601bc0658561000217e4001823d03ca03044fe81d5056e0ad48cf82af022e0044023400f8146158400785f91dba0794059400f8146023476e80b3024a0234065800f01f202fc3a680b91dba045423c807b00ca01bc171870102ca16f427280290c720994281890311f6015401a81ba801f023476e80a301660494046800f019615840ea807b0e0204d40b6816f00020adc248805900ca01bc17181650b7a2e64032806f000200b43e0926c801f068c046849100b201ec032806f05c6032c2b08001001e061c0168027004605940c482a107860dfc88b4023804601ea013c02700f601942b080cb001e061c248805900de0b8c13780d900f60194016808d1dba01bc2b0800115ba37a489a87f703ce0432013c07b00ca1584065800f030e00b404685c302aa008c1048add2b1d008e18081fe801f023476e80a3001e170c059400f824a02342488059014601ec032806f05c6032c0008023230e09bca9480271686014c125826505660aa4123872d075a056c7d98fef1e560de40074027824a02342488059022a028c03d806500de0b8ca948b4304ca0ca40b2944d1c8a13bc1f68335004d02360d1807b017e0232051c1a300f601942b0918f2b72053400580a3092a139c0ba40a3834601ec2b0918f00ca01bc17181fd017e04c203dc12500f6032c2b080af0146033c3a782068147158403d80af01460b82058c001024e2e62051c125019601ec8cf80bd016201c43d08059014502c6092807b00e202f405881650196467c2b080af03aa000401482650f42049c02c8e450ec63a0474484bf1bbd02f603d8561015e3b74059c1a3047a032c014829d097e06ea058c56100f602bc19882e0815f068c09289bb133e01147a4922880f71e840578561034602fc059807b036a02c40bb40b3850a0c1402081651c8a17e2057c7a1034602bc2b080b320fe02c40fe40b38ac206d2058c1a30bf205949be800120fe02fcb3c841a815f0a140b285610bf202b418285150f4102b61828285015a3a7474d85bc815b02b42de8dc3096e39fa056cdc5096e3a02055c17d18e9021611b8084814f13341a740a580021a82051c4cd027502860199336813f1364059409583661372049c04d0501022e0a789de81130c7c5e2408783c2027a041c1c5051101fe3ab822a80f706448b74077832245b203ac0010e5101be38d800080cb1c54000405d84720002026c0bf034608f410887c30b121b2439c8001047206640e187a102760b82025cac3117d011e0928160807b0ce40c38763007a042c0238bb70746012c5e84047808e0ce401e810b0ec6061c0f5888110d2013413f816902e20ce4085803f0192061c47b805d024a03e4794405d8672338416c80ab234d01366d28029009714e47fc4047807a361a01fc087075d00f601e803f0c86473c440886907fe0ce450d802902d203244168d892276333c47b8076807f2efc01ec12509ee00f44c289fd23460e545e7403d807a13dc5d0403d8c7605bc1ff88c48077087401b40338e3e000200ac1250ebe03e42ed8161002a35d45e78c9f0c8210048b3888110fe21a4459891d2822337c89d8da7100200cc0d981c31b22361417d854f0cc6114c178803a8067049406a80350285005609281610ebe00cc06a8035002a322c5da8401087205ac0b6817f19f50056092875f006600d407c8015171200f42b0804d02d60eba01ed07f06b2323a019c75f0366070c0198539024a058407c8f5c8077176c0b6856f0f6e0c340c38a948067322c5da8d6d1aca100408e87b70421005609285db006a0dec27880f90a721e4c3af883711be00cc09b886510ce21ac457890110ee459c0bd84ff03a6074411b845304ca058c5df8937038a2e645e282e107f6051c0ca82c7092a50445d08b6f00a600545238b90806714e41d9813710ca21ac480916709fe114c1328bbf126e07145cc82e1076e59747c7821117420eec1d6400f824a035a003c0bf0346001c993800e800f032c27381a30a4a00f41068033044a1e3434f8305029a04940bc96170abe479431680eb07de001c153400f806600ec01e803f060a118c109822509ce068c292800f00a213c4171807b0f221e4c261891112aa1434774403f824a0c14231820d09ce068c2928edd22761f4c05689792862059c75e403d806600ec0f284d101c2033a01dc5f903c900ce0078033017e0264112814d0346067c0bb880b063600e437581111fbd00ce01981e50346002c2ac86270c4a06cc0898039836600ec11240338ab2089401981b3007200ee18286eb007900e6092855b0ab200cc0d9814d09ce08940d185250096398c11389b702f24caa019c2250346083406086eb0d8a00ca007c00f03c900ce9938230801f37146e1819f001e0c4c78c815d09ce01440a684f1034616ec18c85f91e2e00cc2c29233098a06047898efd008e1adc36c8eb529e6) (ReplayFast.packedGroup 6 0x48c410c809903ca032c1138057004a00aa002c001024a2d644168b5e8007068c09280cb09ce053471f86b1017e067c2de8559044a26dc731846d01de081c01c40018062032c00180010366023c242801a8003068c0928001000a0e0450983c1000600cc56e8203074a57e40bc86a720c6088400787630f421bdc03c83db0a6e0d9c023951b058202041fc85df13fa063476e82c3030606fc08284191e660b94058400f800a000c000827d081a57e41c040058346032c00f8005000600cc8eb87a1044202843bc8023001e004456e8003006600041c192cb2b3d0046017800f8346000c110801f019600cc3d087790046028400e80bf23ae003c76e8001030e1d8c01393d512961a8c36682d7002218940af807d2b3e10a404d4011824a068c00180330f42007c11080cb030e1de40118763004e252c366800f13fa028400280170022176c76e800126b633f41c18081076605e40108045003222740f740278af657da011c02d0c2e061c2ae91d8803f032c00f80010782068c092801f000a008c07c80010006009c0488043002208841a280bf00661e84afc8add081a052a021c00107820dfca154027803e001400180330f4200041e095f90e4a0b0420680e48047007c5098000803f007c0d18125001e1d344fe80050006088476e800102f2032c0108045003203dc08d80c92aa21edc0f3841c803f068c0928031000a000c05f803323ae1e8400881650bb6003c1108edd0002007c4fe8c432c0a4814086959f0d96157c1d98023057a020404b84cd012213bc12a862d01fe1ab4920812b1816032c0108e2f01d214bc6eb4023800600cc013401f834600c4002800300661e841108745003e008c013d1391bb20c12011c023000600cc3d08001087a04e41014023824a068c0018745100e02fc0088165001e088476e800100464d3c065804504ba084420695290882024417583c3016a4f4a011c1a30006088401987a10062201c05f91d70022059400792cd0a32008c20683f6800b1d1c00180330f42001451180870006001405081a300021d1c00180330f42003c00884c5099a1d3c05f91d702ca088401384e7019e008c05582bd057e0124a8d802f87860002002c00100061d3c0198031005e0c140218091000a088a021c125003a000c0198001059e010c07980ce808704940c09617044500be0d180030022134c017803300021d3c3d08043057a0b040e492288087068c7a69229008611347934043800600cc00083c3057d00c60508002805f000c3a380bf0066475c3d0801102ca009e0d186f309ce0b52011c1a307de29fa008c1a3024a000c76e800f00461fe4008817702a608f44fe81fd044200cc00087930f42006c28f80f114461bd414286cd0e92020403880a104e6567c07c82910bc20cda011c011001e000c0198edd00021e849ea95f9078202da00dc003006613647c180768023068c008823d03fa0004509810c8023068c092869702ee054c007823d13fa000c0fe822100663b743d08781003e0a14040802902f2008444e8045021e03dc2028419037d003e0018485005d000e0d180010036000c0a681fd0e8e004410c800f2bf20f042148add017e0f6c1f087632326008c1a080b704f216e40de4023829a17142dd83a909d21f32007c00f0022086401181a3006a003c0bc80110432302c00080030e8e037c2d181fd0bb6006c065824d177e0c8c6948d890c86064c2ce94e30842199c68188892cca21ac0b19455141e09146474023824a2d22008c00300220d5401882228023068c00181fd0bf2000400895f9078210a405f83db004650bc1a94023834600040088003017e0f040fe85f90e4a3e3c1a94011824a3b7400d89fd02f206bc022889d006a3af2001c125019605e4000800301f2284c008802704323b740224011824a006c00080cb000603e450981792b6642840d58029233e00d425f8ec5002222744fe4011824a0004065800301f2284c0bc800f0432302c0c98d288007006c0118219000600440219529005212fc1aa909e808b049402240439dba010a022c4330041010e09280cb00360b0a008c1250046006c10c800301963b74025803100220b0a018c1250002010c7a4804500b5008e09281790002009c011803100863d241b587a08063009c01a800f0036032c01484bf036e3a92013c1250036032c0078b4b15d203f476e8b4c8047049483f801b019605e40078001017e00d4a94802903aa12fc0938023004e3b741914027824a1e8400d87632a5205e43f2810504360b6c0b280a68047049400d8763019654a40ea800f00020ad415b904b010a340a00dc1a3024a01343a5800f0e9a032c01382df0046019401681870e0202fc000840d2bf208f42fc814f04ba024c40381790036015c1519529056e031409a81f3097e06e479f4027824a003c0268b488037068c09280bf0422053c39c802300ba46c4277823d009a17e42ac840d00ca0c743cf85a30002176c3a580cb04ba1d340bc800f05161764293818d008601cc09782f907a60ecc156801b006a004416f80691d41008e0d18125017e000420695f90e7208f402685f90e8a0844049874d100e053c3d08e4512961e0418287c50b9210f40d84011806a3b8a007c01100f601940118165001e139c0d18174801f068c09280230bb60044007807b00ca032c2b08001004e))) (q (q (ReplayFast.packedGroup 6 0xa40a6805109ce07942ed8007001a361c6278ccf0c86024473c8c8f1a06284c07381e6801b0654332883b078e0672003c00300de00146058c1f17de2f640b6863d0b6610145fa811d00be0f0c3db919d01722f9a000c00300de44ecb0d87dd001600142788007007200040068c0b183e2fbc5fa955102da3efc3db803f17ce079c5ec400d800601bc0028665032a019c6678ce1080a0672005c00517222efc2c08b6e800f008c00e80268007006c0d98005003e000c0588b090449000e273814d0366000c067800b017e001a005c02504aa251c02080ac800f033c273814d036651342de802d00d60c1407780488007139c0d9830327f21444027800d001600ac001800680574df43128363016a00d407540078606139c0a681b30b7a00d400340038366077c02a8003005500b6273814d0366033c016808d060a16f401a8150805b033c273814d00e2077406e806b2899007e065801f003600543a081b3000a41fc04e817903b201fc016811f016601745098fd1005e0b8424780732272030c1298172805f02c45848526805b007c00d8015082e09a40d98005005a028403a86f11396515a016c01f0036005403f81d90e8206cc01a800520fe02741828f13091e01cc0618f15030e1e5405d8eb4803f006c0d98035000a41fc04e802900f2015c01680a102ca05e4000801f0b82586c0178dc31b8a3bf472282a304ca47ec062402f803600140d9809d000200b402b811f0166079c5cc8d0302da3f4200fc01b0366001418282db023e079c187401b800a079400d801f012a01b4ac8401f83ca006c06c814f090a0c04674401b815e0794002801b20fe0a1200dc1e501b2053c01481530036124404e800513764af40318039053a2efa00dc1e5000a08344dd809e800b086400281e5042e05e401a801b004a007c11182010062009c4a3858f032a3af200dc0cf00364bc4108401f804a088c4a38201006a2c24a18401b819e15dc00d807701060894a218200803727dc05e4005800a0764b0d802d0152078c509801a800b085c01a809d000a032c0178033006e007c0118039007a05e4013403d808601a2017c217000a00d404e8179005e00f46048b6f014e24dc04283fd17e900f6332807b1992338c5c8803d105a31c400b8ce0805f334c6088d950cce01ea002c03502f20014065802f00de02246b6807f007a324a017c035005e30245b780a7007a01fc5f3402f897200d404e8195005e2f546bc803d194e01fc8d380a3076621fc43b809a807b1004042402f832a0f242c6888d076621a48d38047005d001601a8027006e00c40ca83c90972163444483b310d6469c06580c100450006000803d000900fe01f8004802b00140008014818b06fc00240c180020d9205ec1a3020102ee00084fc8173048c00240b7875e001205ac1a306e902ce09281d48163000409940af8002066a054c0012769029e00080ba8147036c00240a180021c8204ec001038e001204dc0d10009026609281ac812f049413b409381520012048cab50009023e2098004811b0494103408783da001201ac035000902161c9800481070004166407d846a001203dcc97000901e600091e880ef00043bb40738002098a038c1a31c7d01be09289fc80d327c4002406789f60012032c1252655017e0d1832c80bb0494a90405b824a585a02cd5290009015e000885280ab2e940024053800216fa026c1250346489a025c12512f10126092809c808b031c0024043820e001201cc0c9000900de0008da68067000466f403180023642017c143000900b6000875e80570494097402780023072011c001179d007e0008d74803b0014092800103b244ec6d28cdf1f3e041c211887b2202390c0e6812113f9006613d8918802f001403f81d9002e338c00c8775007e21ec61591011426538c65d401982d605b46578937199d005e6bd80048027340c6278309199d0046a668b90801f000460e8d85179e00ec6d34005824a005c0bc80cb003a007c0028b0104221edc0088b5104fa08640008125001e03544de8b43002e2d645a4801304ca05b42b88919123e248c880890510962214a7195df1b5e13fc0668b31031e058402f8a130ece0062008c125002e109c0078b430c82598c01b8010803f0494577401d800204944848017824a005c5b0401b83460f5200bc1a3024a44ec591800f168607645af863f01962bbc8cd87652c361f747df8b1b002e0e9c5968217239e21ec44088c9109600645098b3102f2335c58040198002049400780d516b2151c3ce4017824a032c577913b1646003c5a18fbf163610240ec8b5f080a586c00b87f10fa60ef41958b5104a20da43db87cf023a2d2200bc1a3000244ec007919b03b2005c1e181a0802f068c000812522762c8c5988b0f04c22d648cd961b0de60a0c00781d9276a4cbc18081e30d9641dc04a854680270494084400f801e049400991a316a204940bc8b0103b22d7c0658aef0c8644ec00b8b231cf22cb2009c12516c2014458784710009003e007812516c205e409280cb15de07645af86432c361f745988b010026107c4b98b2d002f0494203842f00a23edc5874011965a24dc5a4400f903205e4022800f02f2004c40c8045002200040928485026609045ac4011824a05e440c804501060894111813f000a1d5c04c81e50196000c138400f824a) (ReplayFast.packedGroup 4 0x1edc0bc80050016302c1738be68017002400080070eae014410887b703b2053c06580d90bb600140058d89191e0f24444886b011e021c17280128017153c00c848a80130004003875700a207640bc8003000a30446ca80891afe314c64984270cce18f40229659012621ec6699101299a0cbc1024007800205e40a780cb0006036400a8007182200c404480171ad9001e000814f0196036400a81d902f200140078007177e302c00b8d64800f00040a780cb01b2000c00a807f02f2001c004809900960162004c00104221b240a780cb01b2000c00a8741000a17e403f80070016002424382310f5a0eec0ec8073099605e400780ab001a0cbc183400d88520ec2005c21102f24164b27806500b100260038001029e032c06c8003002a01fc10881d902f20014182935d00c2149c026802500b6012caf58009142618340524009800207640bc80cb00060084197838d023605b41554007800600040ec800502f2053c065800f01b200542fc8081000e00841c6811b02da02da003c07f04221b2420681d902f2284c04b80090116014c22687d68003032c0008179000601bc002800f000e0e74001806f0bc2029c332800d00761f746d485b3080a289468b811d1a821edc2608e1a800f00141c84001800601bc002961b22761f740bc800b0002)) (q (ReplayFast.packedGroup 1 0x14000814f01b2176c065817903b2001c02887570012002c5df8b6f17aa2df45c4854f032a109c2d8881b023601f4008400b8012000400387570422) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43430 : (runProg 6 (evenMask 217) (s43430,get4 s43430 0) p43430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h88 h96 h103 h104 h118 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s43430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3121 29) 45),(R (R Z7308 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z745 u16 16),Z4247,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),Z6171,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z141,Z3455,(R Z7589 u104 104),Z141⟩,⟨Z983,Z4595,Z983,Z983⟩,⟨Z1789,(R (R Z5451 u60 60) u124 124),Z1789,Z1789⟩,⟨(R Z2457 u16 16),(R Z6540 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z302,Z3672,Z302,Z302⟩,⟨(R Z1169 u24 24),(R (R Z4781 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1948 u54 54),Z5634,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2628,Z6842,Z2628,Z2628⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨Z1382,Z5093,Z1382,Z1382⟩,⟨Z2172,(R (R Z5844 u60 60) u124 124),Z2172,Z2172⟩,⟨(R u103 Z2823 103),(R (R Z7041 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3255,Z7346,(R u65 Z30 65)⟩,⟨(R u96 (R u80 Z817 80) 96),Z4331,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u29 Z1566 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2321 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3501,(R (R Z7653 u24 24) u88 88),(R Z191 u76 76)⟩,⟨(R Z1010 u24 24),Z4679,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1823,Z5504,Z1823,Z1823⟩,⟨(R u113 Z2513 113),Z6718,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3713,Z340,Z340⟩,⟨Z1200,Z4822,Z1200,Z1200⟩,⟨(R u103 Z2023 103),Z5675,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2675 u124 124),(R (R Z6889 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z554,Z3986,Z554,Z554⟩,⟨Z1403,(R (R Z5135 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2188,(R (R Z5867 u60 60) u124 124),Z2188,Z2188⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z7110 u24 24) u88 88) u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,Z7495,(R u65 Z63 65)⟩,⟨Z907,(R (R Z4411 u60 60) u124 124),Z907,Z907⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5381,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u45 Z2338 45),Z6408,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z256,Z3564,Z7691,Z256⟩,⟨(R Z1041 u88 88),(R (R Z4711 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1840,Z5547,Z1840,Z1840⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6769,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3761,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,Z4872,Z1323,Z1323⟩,⟨Z2050,(R (R Z5706 u60 60) u124 124),Z2050,Z2050⟩,⟨(R u118 Z2769 118),Z6925,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4039 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u96 Z1444 96),Z5176,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨(R Z2970 u60 60),Z7209,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3390,Z7529,(R u1 Z100 1)⟩,⟨Z941,Z4496,Z941,Z941⟩,⟨Z1749,Z5413,Z1749,Z1749⟩,⟨(R u45 Z2386 45),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z284,Z3632,(R Z7769 u104 104),Z284⟩,⟨(R (R Z1117 u24 24) u54 54),Z4752,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨(R Z1869 u104 104),(R (R Z5584 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2587 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1350,(R (R Z4902 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨(R u118 Z2785 118),(R (R Z6976 u24 24) u88 88),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4163,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5216,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2246 12),(R (R Z6054 u24 24) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3018,Z7242,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),Z7314,(R u1 Z18 1)⟩,⟨(R u80 Z755 80),Z4252,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5282 u60 60) u124 124),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2306 45),(R (R Z6187 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3462,(R Z7606 u104 104),(R u12 Z159 12)⟩,⟨Z988,Z4608,Z988,Z988⟩,⟨(R u103 Z1798 103),Z5476,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,Z3679,Z314,Z314⟩,⟨Z1174,Z4790,Z1174,Z1174⟩,⟨Z1957,(R (R Z5640 u60 60) u124 124),Z1957,Z1957⟩,⟨(R Z2650 u60 60),Z6849,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z3878,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1388,(R (R Z5099 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2176,(R (R Z5851 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u103 Z2830 103),(R Z7060 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨Z35,(R Z3261 u128 128),Z7356,Z35⟩,⟨Z830,Z4355,Z830,Z830⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5335,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2325 109),(R Z6264 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3510,(R (R (R Z7660 u24 24) u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1019,Z4688,Z1019,Z1019⟩,⟨Z1827,Z5508,Z1827,Z1827⟩,⟨(R u113 Z2517 113),(R Z6740 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3719,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1261 29),Z4831,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5690 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2679 u124 124),(R (R Z6905 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z558,Z4003,Z558,Z558⟩,⟨Z1408,Z5153,Z1408,Z1408⟩,⟨Z2199,(R (R Z5872 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z7129 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3333,(R (R Z7503 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z922,Z4418,Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5387 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),(R Z6420 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z262,Z3572,(R Z7733 u104 104),Z262⟩,⟨(R u29 Z1057 29),Z4719,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,(R (R Z5556 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6773,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u80 Z384 80),Z3773,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1330,(R (R Z4886 u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2055 u39 39),(R (R Z5758 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u118 Z2773 118),Z6948,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u12 Z585 12),Z4044,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1469 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,Z6006,Z2231,Z2231⟩,⟨Z2989,Z7216,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z7550,(R u1 Z104 1)⟩,⟨Z958,Z4506,Z958,Z958⟩,⟨Z1755,Z5417,Z1755,Z1755⟩,⟨(R u109 Z2409 109),(R (R Z6472 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z289,Z3641,Z7776,Z289⟩,⟨(R (R Z1121 u24 24) u54 54),Z4761,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨(R u109 Z1905 109),Z5593,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,Z3847,Z465,Z465⟩,⟨Z1355,Z5064,Z1355,Z1355⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨Z2802,Z6994,Z2802,Z2802⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4179 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),Z5229,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2257 12),Z6068,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3038,Z7250,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3171 64),(R (R Z7332 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z767,Z4293,Z767,Z767⟩,⟨(R u93 Z1532 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z6200,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z177,Z3467,(R (R Z7639 u24 24) u88 88),Z177⟩,⟨Z993,Z4616,Z993,Z993⟩,⟨(R u103 Z1809 103),Z5494,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3694,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1191,Z4799,Z1191,Z1191⟩,⟨(R u118 Z1969 118),Z5646,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2654 u60 60),(R Z6856 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u12 Z517 12),Z3882,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1392,(R (R Z5112 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2180,(R (R Z5857 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2835,(R (R Z7083 u24 24) u88 88),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3272 64),Z7368,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4370,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2330 45),Z6288,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3530,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1029,Z4696,Z1029,Z1029⟩,⟨Z1831,Z5520,Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z6754,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z3729,Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R Z4846 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,Z5696,Z2042,Z2042⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6913,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4016,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1412,Z5159,Z1412,Z1412⟩,⟨Z2212,Z5964,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z7177,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R (R Z7508 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z927,(R (R Z4458 u60 60) u124 124),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5403,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2362 109),(R (R Z6449 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z269,Z3578,Z7739,Z269⟩,⟨(R u93 Z1082 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5573,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,(R (R Z4891 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2107,(R (R Z5780 u60 60) u124 124),Z2107,Z2107⟩,⟨(R u118 Z2777 118),Z6953,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4130,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1474 29),Z5188,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,Z6024,Z2237,Z2237⟩,⟨(R Z2993 u124 124),(R (R (R Z7230 u24 24) u88 88) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,(R (R Z7568 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z967,Z4563,Z967,Z967⟩,⟨Z1760,(R (R Z5428 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u109 Z2420 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z293,Z3647,(R Z7800 u104 104),Z293⟩,⟨Z1138,Z4767,Z1138,Z1138⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨(R u113 Z2605 113),Z6829,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z477,Z3852,Z477,Z477⟩,⟨Z1359,Z5073,Z1359,Z1359⟩,⟨Z2160,Z5809,Z2160,Z2160⟩,⟨Z2815,Z7003,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z708 80),Z4187,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),Z5240,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2270,Z6080,Z2270,Z2270⟩,⟨Z3044,(R Z7257 u104 104),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R (R Z7339 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u80 Z807 80),(R (R Z4304 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),Z5305,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),Z6228,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z186,Z3495,(R (R Z7645 u24 24) u88 88),Z186⟩,⟨Z1003,(R (R Z4663 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1819,(R (R Z5500 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2509 113),(R Z6604 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z332,Z3707,Z332,Z332⟩,⟨(R Z1196 u88 88),Z4809,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2019 103),Z5652,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2666,(R Z6861 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z531,Z3923,Z531,Z531⟩,⟨Z1396,(R (R Z5124 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2184,(R (R Z5863 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u64 Z2848 64),Z7091,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R (R Z7489 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z894,Z4404,Z894,Z894⟩,⟨(R u93 Z1594 93),Z5362,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3538,(R (R Z7676 u24 24) u88 88),Z247⟩,⟨(R Z1036 u88 88),(R (R Z4700 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1835,Z5528,Z1835,Z1835⟩,⟨(R u49 Z2526 49),Z6758,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z3756,Z366,Z366⟩,⟨Z1307,Z4864,Z1307,Z1307⟩,⟨Z2046,Z5700,Z2046,Z2046⟩,⟨(R u118 Z2762 118),(R (R Z6920 u24 24) u88 88),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u12 Z568 12),Z4035,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1421 12),Z5164,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2218,(R (R Z5984 u24 24) u88 88),Z2218,Z2218⟩,⟨Z2953,Z7186,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,Z7516,(R u1 Z90 1)⟩,⟨Z932,Z4466,Z932,Z932⟩,⟨Z1734,(R (R Z5409 u60 60) u124 124),Z1734,Z1734⟩,⟨Z2381,(R (R Z6456 u24 24) u88 88),Z2381,Z2381⟩⟩,⟨⟨Z277,Z3594,(R Z7746 u104 104),Z277⟩,⟨Z1095,(R (R Z4728 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1865 u104 104),(R (R Z5578 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2577 49),Z6807,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R (R Z4898 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u118 Z2781 118),Z6964,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4151,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨Z2997,(R (R Z7235 u24 24) u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3436,(R (R Z7574 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z971,(R (R Z4579 u60 60) u124 124),Z971,Z971⟩,⟨Z1765,Z5439,Z1765,Z1765⟩,⟨(R u109 Z2424 109),(R Z6504 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z297,Z3653,Z297,Z297⟩,⟨Z1148,Z4772,Z1148,Z1148⟩,⟨Z1937,Z5621,Z1937,Z1937⟩,⟨(R u113 Z2615 113),Z6833,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1370,Z5083,Z1370,Z1370⟩,⟨Z2165,(R (R Z5815 u60 60) u124 124),Z2165,Z2165⟩,⟨(R u103 Z2819 103),Z7016,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z712 80),Z4238,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1500,Z5249,Z1500,Z1500⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6123 u24 24) u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R Z7269 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3124 29) 45),Z7310,(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4248,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),Z5279,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),Z6172,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u12 Z152 12),Z3456,(R Z7597 u104 104),(R u12 Z152 12)⟩,⟨Z984,Z4599,Z984,Z984⟩,⟨(R Z1791 u39 39),(R (R Z5470 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u80 Z2468 80),Z6544,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z303,Z3674,Z303,Z303⟩,⟨(R Z1170 u24 24),Z4782,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1949 u54 54),(R (R Z5635 u60 60) u124 124),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2635,Z6845,Z2635,Z2635⟩⟩,⟨⟨(R Z506 u76 76),Z3875,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1383,Z5096,Z1383,Z1383⟩,⟨Z2173,Z5846,Z2173,Z2173⟩,⟨(R u103 Z2827 103),Z7054,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3258 u128 128),Z7353,(R u65 Z31 65)⟩,⟨(R u96 (R u80 Z819 80) 96),Z4332,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u29 Z1567 29),Z5318,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),Z6252,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3503,(R (R Z7654 u24 24) u88 88),(R Z192 u76 76)⟩,⟨(R Z1015 u24 24),(R (R Z4682 u60 60) u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,Z5505,Z1824,Z1824⟩,⟨(R u113 Z2514 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3715,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1254,(R (R Z4823 u60 60) u124 124),Z1254,Z1254⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5677 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2676 u124 124),Z6894,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z555,Z3991,Z555,Z555⟩,⟨Z1404,Z5137,Z1404,Z1404⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨Z2893,(R (R Z7111 u24 24) u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,Z7499,(R u65 Z64 65)⟩,⟨Z908,(R (R Z4412 u60 60) u124 124),Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5383,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2339 45),Z6414,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z259,Z3566,(R Z7697 u104 104),Z259⟩,⟨Z1042,(R (R Z4712 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1842,(R (R Z5548 u60 60) u124 124),Z1842,Z1842⟩,⟨(R u113 Z2550 113),Z6770,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3763,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R (R Z4873 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2051 u39 39),Z5707,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u118 Z2770 118),Z6930,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4040 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u96 Z1450 96),Z5179,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,(R Z5998 u104 104),Z2224,Z2224⟩,⟨Z2978,Z7212,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3392,Z7532,(R u1 Z101 1)⟩,⟨Z942,(R (R Z4502 u60 60) u124 124),Z942,Z942⟩,⟨Z1750,Z5414,Z1750,Z1750⟩,⟨(R u45 Z2394 45),(R (R Z6466 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z285,Z3633,(R Z7770 u104 104),Z285⟩,⟨(R (R Z1118 u24 24) u54 54),Z4754,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨(R Z1870 u104 104),(R (R Z5585 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2588 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1352,Z4903,Z1352,Z1352⟩,⟨Z2150,Z5797,Z2150,Z2150⟩,⟨(R u118 Z2786 118),(R (R Z6979 u24 24) u88 88),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4167,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5217,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2249 12),(R (R Z6055 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3020 u60 60),Z7245,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),Z7316,(R u65 Z19 65)⟩,⟨(R u80 Z756 80),Z4254,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5295 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u45 Z2307 45),(R (R Z6188 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3463,(R (R (R Z7635 u24 24) u88 88) u104 104),(R u12 Z161 12)⟩,⟨Z989,(R (R Z4611 u60 60) u124 124),Z989,Z989⟩,⟨Z1799,(R (R Z5478 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2491 49),(R Z6570 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3689,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1186,Z4793,Z1186,Z1186⟩,⟨(R u118 Z1960 118),Z5643,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2651,Z6850,Z2651,Z2651⟩⟩,⟨⟨(R Z511 u76 76),Z3879,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1389,Z5101,Z1389,Z1389⟩,⟨Z2177,Z5853,Z2177,Z2177⟩,⟨Z2831,Z7064,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3263,Z7360,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4358 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5337 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2326 109),Z6272,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3512,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1023,Z4691,Z1023,Z1023⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R u113 Z2518 113),Z6748,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3721,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z4833,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5693,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2680 u124 124),Z6907,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4011,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1409,(R (R Z5154 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2209,(R (R Z5907 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z7137 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3335,(R (R (R Z7504 u24 24) u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z923,Z4419,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5397,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2359 109),Z6434,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z263,Z3574,Z7734,Z263⟩,⟨(R u93 Z1070 93),Z4720,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z5558,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6775,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u80 Z390 80),Z3774,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1333,Z4887,Z1333,Z1333⟩,⟨Z2056,Z5760,Z2056,Z2056⟩,⟨(R u118 Z2774 118),Z6949,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4047,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1470 29),Z5185,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2233,Z6008,Z2233,Z2233⟩,⟨Z2990,(R (R Z7227 u24 24) u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,Z7554,(R u65 Z115 65)⟩,⟨Z959,Z4510,Z959,Z959⟩,⟨Z1756,Z5419,Z1756,Z1756⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6478 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z290,Z3642,Z7779,Z290⟩,⟨Z1127,Z4763,Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R (R Z5595 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3848,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1356,Z5068,Z1356,Z1356⟩,⟨Z2157,Z5803,Z2157,Z2157⟩,⟨(R Z2810 u39 39),Z6995,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4180 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5230,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2260 12),(R Z6070 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3041,Z7251,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3183 u54 54),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z776,Z4295,Z776,Z776⟩,⟨(R u93 Z1533 93),Z5302,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z6212,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z179,Z3488,(R (R Z7641 u24 24) u88 88),Z179⟩,⟨Z997,Z4618,Z997,Z997⟩,⟨(R u103 Z1810 103),(R (R Z5496 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3696,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1192,Z4801,Z1192,Z1192⟩,⟨(R Z1972 u104 104),(R (R Z5647 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2660,(R Z6857 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z518 12),Z3883,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1393,Z5118,Z1393,Z1393⟩,⟨Z2181,(R (R Z5860 u60 60) u124 124),Z2181,Z2181⟩,⟨Z2840,Z7085,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3278 64),(R Z7371 u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4374,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2331 45),Z6350,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3531,(R (R Z7667 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1030,(R (R Z4697 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1832,Z5523,Z1832,Z1832⟩,⟨Z2522,Z6755,Z2522,Z2522⟩⟩,⟨⟨Z354,Z3733,Z354,Z354⟩,⟨(R u93 Z1293 93),Z4859,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,Z5697,Z2043,Z2043⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6914,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z563 u76 76),Z4023,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨Z2214,Z5966,Z2214,Z2214⟩,⟨(R u113 Z2939 113),Z7178,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z87,Z3353,(R (R Z7509 u24 24) u88 88),Z87⟩,⟨Z929,(R (R Z4459 u60 60) u124 124),Z929,Z929⟩,⟨Z1712,(R (R Z5405 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2363 109),(R (R Z6450 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z270,Z3589,(R Z7741 u104 104),Z270⟩,⟨(R u93 Z1083 93),(R (R Z4725 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,(R (R Z5574 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6795,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z429,Z3797,Z429,Z429⟩,⟨Z1341,(R (R Z4895 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z5781,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u118 Z2778 118),Z6955,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4135,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2238,Z6030,Z2238,Z2238⟩,⟨(R Z2994 u124 124),(R (R Z7231 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u65 Z125 65)⟩,⟨Z968,Z4567,Z968,Z968⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨(R u109 Z2421 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z294,Z3649,(R Z7805 u104 104),Z294⟩,⟨(R u118 Z1139 118),Z4768,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1925,(R (R Z5614 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u113 Z2612 113),Z6830,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1360,Z5075,Z1360,Z1360⟩,⟨Z2161,Z5810,Z2161,Z2161⟩,⟨(R u103 Z2816 103),(R Z7009 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z709 80),Z4214,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,Z6096,Z2273,Z2273⟩,⟨Z3045,Z7258,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3216 64),(R (R Z7341 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u96 (R u80 Z811 80) 96),Z4306,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3496,(R (R Z7646 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1004,(R (R Z4664 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨(R u113 Z2510 113),(R Z6606 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3708,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1197 u88 88),(R (R Z4810 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2020 103),Z5668,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2667,Z6863,Z2667,Z2667⟩⟩,⟨⟨Z538,Z3935,Z538,Z538⟩,⟨Z1400,Z5125,Z1400,Z1400⟩,⟨Z2185,Z5864,Z2185,Z2185⟩,⟨(R u64 Z2857 64),(R (R Z7095 u24 24) u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,Z7490,(R u1 Z44 1)⟩,⟨Z900,Z4406,Z900,Z900⟩,⟨(R u93 Z1595 93),Z5373,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2335 45),Z6380,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z250,Z3540,(R (R Z7683 u24 24) u88 88),Z250⟩,⟨(R Z1037 u88 88),Z4702,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1836,(R (R Z5529 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z6762,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3758,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1316,(R (R Z4865 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2047,Z5701,Z2047,Z2047⟩,⟨(R u118 Z2763 118),Z6922,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u12 Z569 12),Z4036,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1427 12),Z5173,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨Z2964,(R (R Z7203 u24 24) u88 88),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,Z7522,(R u1 Z91 1)⟩,⟨Z933,Z4474,Z933,Z933⟩,⟨Z1735,Z5410,Z1735,Z1735⟩,⟨Z2382,(R (R Z6458 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨Z281,Z3595,Z7748,Z281⟩,⟨Z1101,Z4731,Z1101,Z1101⟩,⟨(R Z1866 u104 104),Z5579,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2578 49),(R Z6810 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3822,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z4899,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5785,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u118 Z2782 118),(R (R Z6971 u24 24) u88 88),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4155,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,Z6048,Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z7238,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,(R (R Z7575 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z979,(R (R Z4580 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1786 u39 39),(R (R Z5440 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2435,Z6528,Z2435,Z2435⟩⟩,⟨⟨Z298,Z3654,Z298,Z298⟩,⟨Z1160,Z4774,Z1160,Z1160⟩,⟨(R Z1945 u54 54),(R (R Z5622 u60 60) u124 124),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2616 113),Z6839,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨Z1375,Z5084,Z1375,Z1375⟩,⟨Z2166,Z5838,Z2166,Z2166⟩,⟨Z2820,Z7018,Z2820,Z2820⟩⟩,⟨⟨Z715,(R (R Z4242 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1505 29),Z5253,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6124 u24 24) u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),Z7275,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3125 29) 45),Z7311,(R u1 Z8 1)⟩,⟨(R Z747 u16 16),Z4250,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z5280,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2300 45),Z6184,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u12 Z155 12),Z3458,Z7599,(R u12 Z155 12)⟩,⟨Z985,Z4606,Z985,Z985⟩,⟨(R u103 Z1796 103),Z5474,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u80 Z2474 80),Z6546,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z306,Z3675,Z306,Z306⟩,⟨(R Z1172 u24 24),Z4783,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1950 u54 54),Z5636,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2647,Z6846,Z2647,Z2647⟩⟩,⟨⟨(R Z507 u76 76),Z3876,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1384,Z5097,Z1384,Z1384⟩,⟨Z2174,(R (R Z5847 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2828,(R (R Z7056 u24 24) u88 88),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3259 u128 128),(R Z7354 u104 104),(R u65 Z32 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z4335,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u29 Z1568 29),Z5322,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2323 109),Z6256,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3505,(R (R Z7657 u24 24) u88 88),(R Z193 u76 76)⟩,⟨Z1017,(R (R Z4683 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1825,(R (R Z5506 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2515 113),(R Z6723 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3716,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z4825,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5679,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2677,Z6901,Z2677,Z2677⟩⟩,⟨⟨Z556,Z3998,Z556,Z556⟩,⟨Z1406,Z5148,Z1406,Z1406⟩,⟨Z2197,(R (R Z5869 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u49 Z2895 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R (R Z7501 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z920,Z4415,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5385,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),Z6416,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z260,Z3568,(R Z7706 u104 104),Z260⟩,⟨(R u29 Z1044 29),Z4715,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z5554,Z1846,Z1846⟩,⟨(R u113 Z2551 113),(R Z6771 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨Z1328,Z4875,Z1328,Z1328⟩,⟨(R Z2052 u39 39),Z5754,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u118 Z2771 118),Z6946,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u12 Z580 12),Z4042,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5180 u60 60) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2225,(R Z6000 u104 104),Z2225,Z2225⟩,⟨Z2979,Z7213,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3393,Z7533,(R u1 Z102 1)⟩,⟨Z953,(R (R Z4503 u60 60) u124 124),Z953,Z953⟩,⟨Z1751,(R (R Z5415 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u45 Z2395 45),(R (R Z6468 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z286,Z3635,(R Z7773 u104 104),Z286⟩,⟨(R (R Z1119 u24 24) u54 54),Z4755,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u49 Z2589 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3842,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1353,Z5058,Z1353,Z1353⟩,⟨Z2151,(R (R Z5799 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2787,Z6992,Z2787,Z2787⟩⟩,⟨⟨Z671,Z4175,Z671,Z671⟩,⟨(R u93 Z1490 93),Z5218,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2251 12),(R (R Z6056 u24 24) u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3023 u60 60),Z7248,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),(R (R Z7320 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u80 Z757 80),Z4262,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5298,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2308 45),Z6192,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z164,Z3464,(R (R Z7636 u24 24) u88 88),Z164⟩,⟨Z991,(R (R Z4612 u60 60) u124 124),Z991,Z991⟩,⟨Z1800,Z5480,Z1800,Z1800⟩,⟨(R u49 Z2492 49),(R Z6572 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3690,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1187,Z4794,Z1187,Z1187⟩,⟨(R u118 Z1967 118),(R (R Z5644 u60 60) u124 124),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2652 u60 60),Z6853,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1390,Z5103,Z1390,Z1390⟩,⟨Z2178,(R (R Z5854 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u103 Z2832 103),Z7066,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3266 64),(R Z7362 u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4359 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5343,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2328 109),Z6284,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3527,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u65 Z226 65)⟩,⟨Z1024,Z4692,Z1024,Z1024⟩,⟨Z1829,Z5517,Z1829,Z1829⟩,⟨(R u113 Z2519 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3724,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R (R Z4835 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z5694,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2681,(R Z6909 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z560 u76 76),Z4012,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1410,Z5156,Z1410,Z1410⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨(R u113 Z2928 113),(R Z7146 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R (R Z7505 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z924,Z4442,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5398,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),Z6436,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z265,Z3575,Z7735,Z265⟩,⟨(R u93 Z1076 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z5567,Z1853,Z1853⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6777,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3793,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1335,Z4888,Z1335,Z1335⟩,⟨Z2083,(R (R Z5771 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u118 Z2775 118),Z6950,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4123,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1472 29),Z5186,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨Z2991,(R (R Z7228 u24 24) u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,Z7562,(R u65 Z116 65)⟩,⟨Z960,Z4555,Z960,Z960⟩,⟨Z1757,Z5425,Z1757,Z1757⟩,⟨(R u109 Z2411 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z291,Z3644,Z7784,Z291⟩,⟨(R u118 Z1128 118),Z4764,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5597,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2603 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3849,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1357,Z5069,Z1357,Z1357⟩,⟨Z2158,(R (R Z5804 u60 60) u124 124),Z2158,Z2158⟩,⟨(R Z2811 u39 39),(R Z7001 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z695 u16 16),Z4182,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5231,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2263 u60 60),(R Z6072 u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3042,Z7254,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u118 Z3201 118),(R (R Z7336 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u80 Z805 80),Z4296,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1534 93),Z5303,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z6222,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z180,Z3489,(R (R Z7643 u24 24) u88 88),Z180⟩,⟨Z998,Z4619,Z998,Z998⟩,⟨Z1815,Z5498,Z1815,Z1815⟩,⟨(R u113 Z2507 113),Z6588,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z329,Z3703,Z329,Z329⟩,⟨Z1193,Z4806,Z1193,Z1193⟩,⟨(R u103 Z2015 103),(R (R Z5650 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2661,(R Z6859 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u12 Z519 12),Z3885,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1394,Z5120,Z1394,Z1394⟩,⟨Z2182,(R (R Z5861 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u64 Z2845 64),Z7088,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R Z3288 u32 32) 64),(R Z7375 u104 104),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4384,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5358,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2332 45),(R (R Z6354 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3533,(R (R Z7670 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1031,(R (R Z4698 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1833,Z5526,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z6756 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z357,Z3735,Z357,Z357⟩,⟨(R u93 Z1299 93),Z4862,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,Z5698,Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z6915,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z564,Z4027,Z564,Z564⟩,⟨Z1415,(R (R Z5162 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2215,Z5968,Z2215,Z2215⟩,⟨Z2942,(R Z7180 u104 104),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z88,Z3357,(R (R Z7510 u24 24) u88 88),Z88⟩,⟨Z930,(R (R Z4460 u60 60) u124 124),Z930,Z930⟩,⟨Z1723,Z5407,Z1723,Z1723⟩,⟨(R u109 Z2364 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z275,Z3591,(R Z7742 u104 104),Z275⟩,⟨(R u93 Z1088 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z5576,Z1860,Z1860⟩,⟨Z2575,Z6800,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z4896,Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5782,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u118 Z2779 118),Z6957,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,⟨(R u29 Z1477 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,Z6032,Z2239,Z2239⟩,⟨(R Z2995 u124 124),(R (R Z7232 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R (R Z7571 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z969,Z4575,Z969,Z969⟩,⟨Z1762,Z5436,Z1762,Z1762⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6488 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z295,Z3651,Z7820,Z295⟩,⟨(R u118 Z1140 118),Z4769,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1928,Z5618,Z1928,Z1928⟩,⟨(R u113 Z2613 113),(R Z6831 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z491,Z3855,Z491,Z491⟩,⟨Z1368,Z5079,Z1368,Z1368⟩,⟨Z2162,(R (R Z5811 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2817,(R Z7010 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z710 80),Z4215,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1498 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2279,Z6118,Z2279,Z2279⟩,⟨(R Z3046 u124 124),Z7259,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3218 64),Z7343,(R u65 Z28 65)⟩,⟨(R u80 Z812 80),Z4318,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1564 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3498,(R (R Z7649 u24 24) u88 88),(R Z189 u76 76)⟩,⟨Z1005,Z4667,Z1005,Z1005⟩,⟨Z1821,Z5502,Z1821,Z1821⟩,⟨(R u113 Z2511 113),(R Z6608 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3710,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1198 u88 88),Z4812,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z5669 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2670,Z6871,Z2670,Z2670⟩⟩,⟨⟨Z550,Z3979,Z550,Z550⟩,⟨Z1401,Z5132,Z1401,Z1401⟩,⟨Z2186,Z5865,Z2186,Z2186⟩,⟨(R (R Z2863 u24 24) u54 54),(R (R Z7107 u24 24) u88 88),(R (R Z2863 u24 24) u54 54),(R (R Z2863 u24 24) u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,Z7491,(R u1 Z45 1)⟩,⟨Z901,Z4407,Z901,Z901⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5379 u60 60) u124 124),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u45 Z2336 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z251,Z3542,Z7688,Z251⟩,⟨(R Z1038 u88 88),Z4704,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,Z5531,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R (R Z6767 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3759,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1321,Z4869,Z1321,Z1321⟩,⟨Z2048,(R (R Z5702 u60 60) u124 124),Z2048,Z2048⟩,⟨(R u118 Z2764 118),Z6923,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4037 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u96 Z1440 96),Z5174,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2220,Z5992,Z2220,Z2220⟩,⟨Z2965,Z7204,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,Z7524,(R u1 Z92 1)⟩,⟨Z934,Z4491,Z934,Z934⟩,⟨Z1736,Z5411,Z1736,Z1736⟩,⟨(R u45 Z2383 45),(R (R Z6460 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3613,Z7751,Z282⟩,⟨Z1112,Z4732,Z1112,Z1112⟩,⟨(R Z1867 u104 104),Z5580,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z4900,Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u118 Z2783 118),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4156,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5213,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2243,Z6050,Z2243,Z2243⟩,⟨Z2999,(R Z7240 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R (R Z7576 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z980,Z4583,Z980,Z980⟩,⟨(R Z1787 u39 39),Z5442,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u64 Z2449 64),Z6536,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z299,Z3656,Z299,Z299⟩,⟨Z1164,Z4775,Z1164,Z1164⟩,⟨Z1946,Z5623,Z1946,Z1946⟩,⟨(R u113 Z2617 113),(R Z6840 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨Z1380,(R (R Z5085 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2170,Z5839,Z2170,Z2170⟩,⟨(R u103 Z2821 103),Z7020,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z722,(R (R Z4243 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1506 29),Z5254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6138 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),Z7276,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3141 93) 109),Z7313,(R u1 Z11 1)⟩,⟨(R Z748 u16 16),Z4251,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5281,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2303 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u12 Z158 12),Z3460,(R Z7605 u104 104),(R u12 Z158 12)⟩,⟨Z986,Z4607,Z986,Z986⟩,⟨(R u103 Z1797 103),Z5475,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6548,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z308,Z3677,Z308,Z308⟩,⟨(R Z1173 u24 24),Z4784,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u118 Z1956 118),Z5638,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2649 u60 60),(R Z6848 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z508 u76 76),Z3877,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1385,Z5098,Z1385,Z1385⟩,⟨Z2175,(R (R Z5850 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u103 Z2829 103),Z7057,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3260 u128 128),Z7355,(R u65 Z34 65)⟩,⟨(R u80 (R Z825 u76 76) 80),Z4347,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2324 109),Z6260,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3506,(R (R Z7658 u24 24) u88 88),Z194⟩,⟨Z1018,Z4687,Z1018,Z1018⟩,⟨Z1826,(R (R Z5507 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2516 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3718,Z343,Z343⟩,⟨(R u29 Z1260 29),Z4829,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5688,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2678 u124 124),Z6903,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z557,Z3999,Z557,Z557⟩,⟨Z1407,Z5152,Z1407,Z1407⟩,⟨Z2198,(R (R Z5870 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u49 Z2901 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,(R (R Z7502 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z921,Z4416,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5386,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6418 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3569,(R Z7709 u104 104),Z261⟩,⟨(R u29 Z1050 29),Z4716,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z5555,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6772,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3767,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1329,Z4885,Z1329,Z1329⟩,⟨(R Z2053 u39 39),Z5757,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u118 Z2772 118),(R (R Z6947 u24 24) u88 88),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u12 Z581 12),Z4043,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1468 29),Z5183,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z6004,Z2230,Z2230⟩,⟨Z2982,(R (R Z7215 u24 24) u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3394,Z7546,(R u1 Z103 1)⟩,⟨Z954,(R (R Z4504 u60 60) u124 124),Z954,Z954⟩,⟨Z1753,(R (R Z5416 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u45 Z2398 45),(R (R Z6470 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z288,Z3639,(R Z7774 u104 104),Z288⟩,⟨(R Z1120 u54 54),Z4756,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5592,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2590 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3843,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1354,Z5061,Z1354,Z1354⟩,⟨Z2152,Z5800,Z2152,Z2152⟩,⟨Z2796,(R Z6993 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4178 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2255 12),Z6060,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3037,(R Z7249 u104 104),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7322,(R u65 Z21 65)⟩,⟨(R u80 Z758 80),Z4274,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z5299,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z6196,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z174,Z3465,(R (R Z7637 u24 24) u88 88),Z174⟩,⟨Z992,Z4615,Z992,Z992⟩,⟨(R u103 Z1808 103),(R (R Z5491 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2495 49),Z6576,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3691,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1190,(R (R Z4796 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1968,Z5645,Z1968,Z1968⟩,⟨(R Z2653 u60 60),Z6854,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u12 Z513 12),Z3881,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1391,Z5110,Z1391,Z1391⟩,⟨Z2179,Z5855,Z2179,Z2179⟩,⟨(R u103 Z2833 103),Z7082,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3267 64),Z7364,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4360 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5345,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2329,Z6286,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3528,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u65 Z227 65)⟩,⟨Z1025,Z4694,Z1025,Z1025⟩,⟨Z1830,(R (R Z5518 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2520 113),Z6753,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z347,Z3726,Z347,Z347⟩,⟨(R u93 Z1287 93),Z4839,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R (R Z5695 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6910,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z561 u76 76),Z4015,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1411,Z5158,Z1411,Z1411⟩,⟨Z2211,Z5958,Z2211,Z2211⟩,⟨(R u113 Z2933 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R (R Z7506 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z926,Z4454,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5400 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2361 109),Z6440,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z267,Z3577,Z7738,Z267⟩,⟨(R u93 Z1077 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R (R Z5569 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6793,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,⟨Z1336,Z4889,Z1336,Z1336⟩,⟨(R u45 Z2084 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u118 Z2776 118),Z6952,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4126,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z6020,Z2236,Z2236⟩,⟨Z2992,(R (R Z7229 u24 24) u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3401,(R (R Z7567 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z962,Z4556,Z962,Z962⟩,⟨Z1759,Z5426,Z1759,Z1759⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6482 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z292,Z3645,(R Z7797 u104 104),Z292⟩,⟨(R u118 Z1131 118),(R (R Z4765 u60 60) u124 124),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5608,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2604 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3850,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1358,(R (R Z5070 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2159,(R (R Z5808 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2812 u39 39),Z7002,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z696,Z4183,Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2269,Z6075,Z2269,Z2269⟩,⟨Z3043,Z7255,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3207 u128 128),(R (R Z7337 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u96 (R u80 Z806 80) 96),(R (R Z4302 u60 60) u124 124),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u93 Z1535 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z183,Z3493,(R (R (R Z7644 u24 24) u88 88) u104 104),Z183⟩,⟨Z999,(R (R Z4662 u60 60) u124 124),Z999,Z999⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z6596,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3706,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1195 u88 88),Z4808,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z5651 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2664,(R Z6860 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u12 Z522 12),Z3890,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨Z2183,Z5862,Z2183,Z2183⟩,⟨Z2846,Z7089,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,Z7381,(R u1 Z42 1)⟩,⟨Z883,Z4399,Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2333 45),(R (R Z6356 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3536,(R (R Z7674 u24 24) u88 88),Z244⟩,⟨Z1035,(R (R Z4699 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨(R u49 Z2525 49),Z6757,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3741,Z360,Z360⟩,⟨Z1304,Z4863,Z1304,Z1304⟩,⟨Z2045,(R (R Z5699 u60 60) u124 124),Z2045,Z2045⟩,⟨(R u113 Z2720 113),Z6918,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4034,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),Z5163,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2217,(R (R Z5982 u24 24) u88 88),Z2217,Z2217⟩,⟨Z2946,Z7181,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7512,(R u1 Z89 1)⟩,⟨Z931,Z4462,Z931,Z931⟩,⟨Z1733,Z5408,Z1733,Z1733⟩,⟨(R u109 Z2365 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z276,Z3593,(R Z7745 u104 104),Z276⟩,⟨Z1091,(R (R Z4727 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1864,Z5577,Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z4897,Z1344,Z1344⟩,⟨(R u109 Z2116 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u118 Z2780 118),(R (R Z6959 u24 24) u88 88),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4150,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5203,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2240,Z6036,Z2240,Z2240⟩,⟨(R Z2996 u124 124),(R (R Z7234 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,(R (R Z7572 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z970,Z4576,Z970,Z970⟩,⟨Z1763,Z5438,Z1763,Z1763⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6500,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z296,Z3652,Z296,Z296⟩,⟨(R Z1142 u88 88),Z4770,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,Z5620,Z1931,Z1931⟩,⟨(R u113 Z2614 113),Z6832,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z492,Z3857,Z492,Z492⟩,⟨Z1369,Z5081,Z1369,Z1369⟩,⟨Z2164,(R (R Z5814 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2818,(R Z7013 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z711 80),Z4216,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1499 93),Z5248,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6122 u24 24) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),(R Z7266 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3237,(R Z7345 u104 104),(R u65 Z29 65)⟩,⟨(R u96 (R u80 Z813 80) 96),Z4330,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u29 Z1565 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2320 109),(R (R Z6247 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z190,Z3500,(R (R (R Z7652 u24 24) u88 88) u104 104),Z190⟩,⟨Z1009,Z4671,Z1009,Z1009⟩,⟨Z1822,(R (R Z5503 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2512 113),Z6632,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3712,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1199 u88 88),Z4821,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2022 103),Z5674,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2673,Z6887,Z2673,Z2673⟩⟩,⟨⟨Z551,Z3983,Z551,Z551⟩,⟨Z1402,Z5133,Z1402,Z1402⟩,⟨Z2187,(R (R Z5866 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u118 Z2867 118),(R (R Z7108 u24 24) u88 88),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,Z7492,(R u65 Z62 65)⟩,⟨Z906,(R (R Z4410 u60 60) u124 124),Z906,Z906⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5380,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u45 Z2337 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z255,Z3563,(R Z7689 u104 104),Z255⟩,⟨(R Z1040 u88 88),Z4708,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,Z5542,Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6768,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3760,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,Z4871,Z1322,Z1322⟩,⟨Z2049,(R (R Z5705 u60 60) u124 124),Z2049,Z2049⟩,⟨(R u118 Z2768 118),(R Z6924 u104 104),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4038 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1441,(R (R Z5175 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2222,Z5994,Z2222,Z2222⟩,⟨(R Z2968 u60 60),Z7205,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,Z7525,(R u1 Z99 1)⟩,⟨Z936,Z4494,Z936,Z936⟩,⟨Z1737,(R (R Z5412 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u45 Z2385 45),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z283,Z3620,Z7756,Z283⟩,⟨(R Z1116 u24 24),Z4751,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,(R (R Z5581 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2586 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R (R Z4901 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2133,(R (R Z5787 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u118 Z2784 118),(R (R Z6975 u24 24) u88 88),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4162,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5215,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2244,Z6052,Z2244,Z2244⟩,⟨Z3011,Z7241,Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z139,Z3454,Z7582,Z139⟩,⟨Z981,Z4587,Z981,Z981⟩,⟨(R Z1788 u39 39),Z5449,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u64 Z2452 64),(R Z6538 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z300,Z3671,Z300,Z300⟩,⟨Z1167,Z4779,Z1167,Z1167⟩,⟨(R Z1947 u54 54),Z5633,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2626,Z6841,Z2626,Z2626⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨Z1381,Z5088,Z1381,Z1381⟩,⟨Z2171,(R (R Z5840 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2822,Z7039,Z2822,Z2822⟩⟩,⟨⟨Z724,(R (R Z4244 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1507 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),(R Z6140 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7307,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43430 ok43430)
